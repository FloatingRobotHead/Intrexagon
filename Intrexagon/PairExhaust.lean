module

public import Intrexagon.ColumnLimit
public import Intrexagon.PairEject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

def RigidPairs (f : ℝ → Strip) (I : Set ℝ) (S : ℝ → ℝ → Prop) (M : Strip ≃ₜ Strip) :=
  ∀ i ∈ I, ∀ j ∈ I, S i j → (M (f i)).2 = (M (f j)).2 →
    Still f I M i ∧ Still f I M j

structure Horizontal (F : Set Strip) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F

variable {S : ℝ → ℝ → Prop}

structure Restorable (f : ℝ → Strip) (I : Set ℝ) (S : ℝ → ℝ → Prop) (F : Set Strip)
    (u : Z) (M : Strip ≃ₜ Strip) : Prop extends Horizontal F M where
  thin : ∀ v, Thin (M ∘ f) I v
  restore : ∀ ε > 0, ∃ N, Horizontal F N ∧ OutsideAgree M N u ε ∧ (∀ v, Thin (N ∘ f) I v) ∧ RigidPairs f I S N

theorem Restorable.rigid (a : Restorable f I S F u M)
    (mi : i ∈ I) (mj : j ∈ I) (s : S i j)
    (e : (M (f i)).2 = (M (f j)).2) (n : (M (f i)).2 ≠ u) (c : ContinuousOn f I) :
    Still f I M i ∧ Still f I M j := by
  obtain ⟨ε,q,v⟩ := exists_between (dist_pos.mpr n)
  obtain ⟨N,_,agree,_,r⟩ := a.restore ε q
  have x := agree.local _ v
  have y := agree.local (f j) (by rwa [← e])
  obtain ⟨si,sj⟩ := r _ mi _ mj s (by rw [← x.self_of_nhds,← y.self_of_nhds,e])
  exact ⟨((c _ mi).eventually x).and si |>.mono fun _ h => h.1.trans h.2,
    ((c _ mj).eventually y).and sj |>.mono fun _ h => h.1.trans h.2⟩

structure Exhausted (f : ℝ → Strip) (I P Q : Set ℝ) (b : ℝ) (F : Set Strip)
    (B : Set ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  thin : ∀ v, Thin (M ∘ f) I v
  center : M (f b) = f b
  fiber : ∀ i ∈ I, (M (f i)).2 = (f b).2 → (f i).2 = (f b).2 ∧ i ∉ B
  kept : ∀ i ∈ I, ∀ j ∈ I, adverse f P Q i j →
    (M (f i)).2 = (M (f j)).2 → (M (f i)).2 ≠ (f b).2 →
      Still f I M i ∧ Still f I M j

def heldTimes (f : ℝ → Strip) (I : Set ℝ) (u : Z) (B : Set ℝ) (d : ℝ) :=
  (I ∩ B) ∪ (I ∩ f ⁻¹' wall u d)

theorem held_compact (c : ContinuousOn f I) (a : IsCompact I) (k : IsCompact B) :
    IsCompact (heldTimes f I u B δ) :=
  (a.inter k).union (a.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed a.isClosed (wall_closed u δ)) inter_subset_left)

theorem held_mono {s : ℝ} (inc : B ⊆ D) (k : δ ≤ s) :
    heldTimes f I u B s ⊆ heldTimes f I u D δ := by
  rintro x (m|m)
  · exact .inl ⟨m.1,inc m.2⟩
  exact .inr ⟨m.1,fun v => m.2 (ball_subset_ball k v)⟩

theorem held_miss {S : ℝ → ℝ → Prop}
    (q : Eject f I S F u B M) (pos : 0 < δ) :
    ColumnFree ((M ∘ f) '' heldTimes f I u B δ) u := by
  rintro _ e ⟨i,m,rfl⟩
  have m0 : i ∈ I := m.elim And.left And.left
  obtain ⟨a,t⟩ := q.removes i m0 e
  have y : (f i).2 = u := (congrArg Prod.snd (t.at_point m0)).symm.trans e
  exact m.elim (fun b => a b.2) (fun b => b.2 (show (f i).2 ∈ ball u δ by
    rw [y]; exact mem_ball_self pos))

def AnchoredStep (f : ℝ → Strip) (I : Set ℝ) (u : Z) (B : Set ℝ)
    (d : ℝ) (M N : Strip ≃ₜ Strip) :=
  (∀ x, (M x).2 ∉ ball u d → N x = M x) ∧
  ∀ i ∈ heldTimes f I u B d, N (f i) = M (f i)

variable {E : Set Strip} {X : Set ℝ}

theorem reserved_clear_step (c : ContinuousOn f (Icc L R))
    (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f b).2)
    (k : IsCompact B) (o : IsCompact D) (v : ReservedCover f (Icc L R) P Q b X E D)
    (e : Eject f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 B M) (a : Stays f (Icc L R) M X)
    (pos : 0 < δ) (pε : 0 < ε) :
    ∃ N, Stack.Small N ε ∧ Eject f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 (B ∪ D) (M.trans N) ∧
      Stays f (Icc L R) (M.trans N) X ∧ AnchoredStep f (Icc L R) (f b).2 B δ M (M.trans N) := by
  let A := heldTimes f (Icc L R) (f b).2 B δ
  let G := F ∪ wall (f b).2 δ ∪ (M ∘ f) '' A
  have cg : IsClosed G := by
    have z : A ⊆ Icc L R := union_subset inter_subset_left inter_subset_left
    exact (cf.union (wall_closed _ _)).union ((held_compact c isCompact_Icc k
      (u := (f b).2) (δ := δ)).image_of_continuousOn
      (M.continuous.comp_continuousOn (c.mono z))).isClosed
  have fg : Clear.Free (M ∘ f) (Icc L R) G (f b).2 := by
    rintro x y ((m|m)|m)
    · exact free_follows fr e x y m
    · exact m (show ((M ∘ f) x).2 ∈ ball (f b).2 δ by rw [y.2]; exact mem_ball_self pos)
    exact held_miss e pos _ y.2 m
  obtain ⟨N,sm,w,j⟩ := v.compact c isCompact_Icc o e a cg fg pε
  have sub : F ∪ E ⊆ G ∪ E := union_subset_union (fun _ m => .inl (.inl m)) Subset.rfl
  exact ⟨N,sm,e.trans (w.restrict sub),a.trans j,fun _ m => w.fixed (.inl (.inl (.inr m))),
    fun _ m => w.fixed (.inl (.inr (mem_image_of_mem _ m)))⟩

theorem reserved_clear_exhaustion (c : ContinuousOn f (Icc L R)) (thin : ∀ u, Thin f (Icc L R) u)
    (s : b ∈ X ∧ X ⊆ Icc L R) (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f b).2)
    (cover : ReservedCover f (Icc L R) P Q b X E B) :
    ∃ M, Exhausted f (Icc L R) P Q b (F ∪ E) B M ∧
      (∀ i ∈ X, M (f i) = f i) ∧
      Restorable f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 M := by
  let O := {i | ∃ W ∈ 𝓝 i, ReservedAt f (Icc L R) P Q b X E W}
  have op : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro i ⟨W,n,a⟩
    exact mem_of_superset (mem_interior_iff_mem_nhds.mpr n |> isOpen_interior.mem_nhds)
      fun _ y => ⟨W,mem_interior_iff_mem_nhds.mp y,a⟩
  let := op.locallyCompactSpace
  let U : ℕ → Set ℝ
    | 0 => ∅
    | n+1 => Subtype.val '' compactCovering O n
  have inc : Monotone U := by
    apply monotone_nat_of_le_succ
    rintro (_|n)
    · exact empty_subset _
    exact image_mono (compactCovering_subset O (Nat.le_succ n))
  have k : ∀ n, IsCompact (U n) := by
    rintro (_|n)
    · exact isCompact_empty
    exact (isCompact_compactCovering O n).image continuous_subtype_val
  have v (n : ℕ) : ReservedCover f (Icc L R) P Q b X E (U (n+1)) := by
    rintro _ ⟨i,_,rfl⟩ _
    exact i.property
  obtain ⟨d,dec,pos,tend⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let V (n : ℕ) (M : Strip ≃ₜ Strip) :=
    Eject f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 (U n) M ∧ Stays f (Icc L R) M X
  let link n := AnchoredStep f (Icc L R) (f b).2 (U n) (d n)
  have base : V 0 (Homeomorph.refl _) := by
    exact ⟨Eject.refl thin _ _ _ (fun _ _ => notMem_empty _),
      fun _ _ => Eventually.of_forall fun _ => rfl⟩
  obtain ⟨A,M,_,all,rel,ct⟩ := PL.convergent_moves V link base (by
    intro n G m ε pe
    obtain ⟨N,z,w,a,q⟩ := reserved_clear_step c cf fr (k n) (k (n+1)) (v n) m.1 m.2 (pos n) pe
    rw [union_eq_self_of_subset_left (inc (Nat.le_succ n))] at w
    exact ⟨N,z,⟨w,a⟩,q⟩)
  have agree (n) : OutsideAgree M (A n) (f b).2 (d n) := by
    apply OutsideAgree.symm
    intro x m
    symm
    apply fixed_limit ct
    intro j le e
    apply (rel j).1
    rw [e]
    exact fun z => m (ball_subset_ball (dec.antitone le) z)
  have held (i) (n) (m : i ∈ heldTimes f (Icc L R) (f b).2 (U n) (d n)) :
      M (f i) = A n (f i) :=
    fixed_limit ct (fun j l _ => (rel j).2 i (held_mono (inc l) (dec.antitone l) m))
  have fiber (i) (mi : i ∈ Icc L R) (e : (M (f i)).2 = (f b).2) :
      (f i).2 = (f b).2 ∧ i ∉ B := by
    have miss (n) : i ∉ heldTimes f (Icc L R) (f b).2 (U n) (d n) := by
      intro y
      exact held_miss (all n).1 (pos n) _ e ⟨i,y,(held i n y).symm⟩
    have eq : (f i).2 = (f b).2 := by
      by_contra q
      obtain ⟨n,g⟩ := (tend.eventually (gt_mem_nhds (dist_pos.mpr q))).exists
      exact miss n (.inr ⟨mi,fun a => g.not_gt a⟩)
    refine ⟨eq,fun m => ?_⟩
    let x : O := ⟨i,cover i m ⟨mi,eq⟩⟩
    obtain ⟨n,h⟩ := exists_mem_compactCovering x
    exact miss (n+1) (.inl ⟨mi,x,h,rfl⟩)
  have heldX (i) (m : i ∈ X) : M (f i) = f i := tendsto_nhds_unique (PL.eval_limit ct _)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (((all n).2 i m).at_point (s.2 m)).symm))
  have res : Restorable f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 M := by
    refine ⟨⟨PL.Made.limit (fun n => (all n).1.approx) ct
      (OutsideAgree.settles agree tend),?_,?_⟩,?_,?_⟩
    · intro x
      exact tendsto_nhds_unique (PL.eval_limit ct x).fst_nhds
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((all n).1.height x).symm))
    · intro x m
      exact tendsto_nhds_unique (PL.eval_limit ct x)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((all n).1.fixed m).symm))
    · intro v
      by_cases e : v = (f b).2
      · subst v
        exact (thin _).of_subset ordConnected_Icc (fun i m y => (fiber i m y).1)
      obtain ⟨n,l⟩ := (tend.eventually (gt_mem_nhds (dist_pos.mpr e))).exists
      refine ((all n).1.thin _).of_subset ordConnected_Icc ?_
      intro i m y
      have p : M (f i) ∈ wall (f b).2 (d n) :=
        not_lt.mpr (l.le.trans_eq (congrArg (dist · (f b).2) y.symm))
      exact (congrArg Prod.snd (agree n p)).symm.trans y
    intro ε pε
    obtain ⟨n,low⟩ := (tend.eventually (gt_mem_nhds pε)).exists
    have v := (all n).1
    exact ⟨A n,⟨v.approx,v.height,v.fixed⟩,(agree n).mono low.le,v.thin,v.keeps⟩
  exact ⟨M,⟨res.approx,res.height,res.fixed,res.thin,heldX b s.1,fiber,
    fun _ mi _ mj lt eq ne => res.rigid mi mj lt eq ne c⟩,heldX,res⟩

theorem MiddleData.exhaust_cover (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f b).2)
    (v : ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) b F B M ∧
      Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f b).2 M := by
  obtain ⟨M,e,_,a⟩ := Tame.Level.reserved_clear_exhaustion h.frame.cont h.frame.thin
    ⟨rfl,singleton_subset_iff.mpr s.mem⟩ cf fr v
  rw [union_empty] at e a
  exact ⟨M,e,a⟩

theorem MiddleData.eject_exhaustion (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (cf : IsClosed F) (fr : ColumnFree F (f b).2)
    (U : ℕ → Set ℝ) (_u0 : U 0 = ∅) (_inc : Monotone U) (_k : ∀ n, IsCompact (U n))
    (v : ∀ n, RemovableAt f (Icc L R) b (U n)) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) b F (⋃ n, U n) M := by
  have localCover : RemovableAt f (Icc L R) b (⋃ n, U n) := by
    rintro i m h
    obtain ⟨n,y⟩ := mem_iUnion.mp m
    exact v n i y h
  obtain ⟨M,e,_⟩ := h.exhaust_cover s cf fr.free (h.removable_cover s localCover)
  exact ⟨M,e⟩

end
end Tame.Level

end
