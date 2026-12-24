module

public import Intrexagon.TwinChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j u k x r h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ} {T P Q : Set ℝ}
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {δ : ℝ}

def HighChoices (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ) :=
  ∀ T ⊆ conflicts (Chord.image J K p) P Q, IsPreconnected T →
    ∀ k, Signed m k → (∀ i ∈ T, ordinate J K p i = k) → chosenSign J K p k T Q

def RankSpace (J : Camera) (K : Knot) (p : ℝ) (I P Q : Set ℝ) :=
  Pieces (Chord.image J K p) I P Q ∧ (∀ i ∈ I, front J K p i) ∧ (∀ i ∈ P, i ∉ closure Q)

theorem HighChoices.groups (c : HighChoices J K p m P Q)
    (b0 : RankSpace J K p I P Q) :
    groupSigns (Chord.image J K p) (tests (Chord.image J K p) P Q) (marked J K p m P Q) := by
  obtain ⟨tk,v,y⟩ := b0
  have low (j) (mj : j ∈ closure Q) := v j (closure_minimal tk.last tk.comp.isClosed mj)
  cases m with
  | straight =>
    have s : byLevel J K p P Q := fun _ sub con k => c _ sub con k (Or.inr rfl)
    have g := tk.signs (fun _ a => y _ a.1) (s.motion (fun _ e => v _ (tk.first e)) low)
    exact fun T t h => g T (fun _ w => (t w).1) h
  | plane =>
    intro T sub con
    have h (i) (mi : i ∈ T) := (sub mi).1
    have g := c T (fun _ u => (sub u).1) con 0 (.inl rfl) (fun _ z => signed_plane (sub z).2)
    have d := g.safe (P := P) (fun _ z => v _ (tk.first (h _ z).1)) low
    exact d.imp (fun a _ b => tk.safe (y _ (h _ b).1) (a _ b))
      (fun a _ b => tk.safe (y _ (h _ b).1) (a _ b))

theorem RankSpace.limit (v : RankSpace J K p I P Q)
    (mi : i ∈ P) (m : (i,j) ∈ closure (ordinaryErrors J K p P Q)) : Bond J K p j i := by
  obtain ⟨tk,f,w⟩ := v
  have mj := (ordinary_closure m).2
  have eq : j ≠ i := fun y => w _ mi (y ▸ mj)
  have ii := tk.first mi
  have jj := closure_minimal tk.last tk.comp.isClosed mj
  obtain ⟨u,z,r⟩ := exists_seq_forall_of_frequently
    ((mem_closure_iff_frequently.mp m).mono fun _ e => e.2.2.1)
  obtain ⟨_,zi,fi⟩ := (f _ ii).near tendsto_const_nhds z.fst_nhds
  obtain ⟨_,zj,fj⟩ := (f _ jj).near tendsto_const_nhds z.snd_nhds
  have same := tendsto_nhds_unique (fj.congr (fun n => (r n).same)) fi
  have le := le_of_tendsto_of_tendsto zj zi (Eventually.of_forall fun n => (r n).lt.le)
  exact ⟨f _ jj,f _ ii,same,le.lt_of_ne (fun y => eq (tk.inj jj ii (Prod.ext y same)))⟩

theorem HighChoices.avoid (c : HighChoices J K p .plane P Q)
    (v : RankSpace J K p I P Q) (w : LowerBy (Chord.image J K p) f I)
    (mi : i ∈ marked J K p .plane P Q) :
    f i ∉ envelope f (ordinaryErrors J K p P Q) := by
  obtain ⟨tk,live,d⟩ := v
  have p0 := mi.1.1
  have y := signed_plane mi.2
  apply (tk.lower w).avoid ordinary_sub (tk.first p0)
    ((congrArg Prod.snd (w.fixed (tk.first p0))).trans y)
  · intro j z
    have r := RankSpace.limit ⟨tk,live,d⟩ p0 z
    have a := c {i} (singleton_subset_iff.mpr mi.1) isPreconnected_singleton 0 (.inl rfl)
      (by simpa using y)
    have n : ¬ Full (level J K p 0) j i := by
      intro u
      exact a.elim (fun b => b _ rfl _ (ordinary_closure z).2 r u.1)
        (fun b => b _ rfl _ (ordinary_closure z).2 r u.2)
    rw [← y] at n
    obtain ⟨x,e,b⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
      (pin_level r.high r.low n)).exists
    exact e.2.2.2 ((b e.2.2.1).trans y)
  exact fun _ e => d i p0 (ordinary_closure e).2

theorem HighChoices.clear (c : HighChoices J K p m P Q)
    (v : RankSpace J K p I P Q) (w : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (fr : FreeSigned J K p m f P Q F) :
    ClearsSigned J K p m f I P Q F := by
  classical
  intro δ pos
  let E := if m = .plane then envelope f (ordinaryErrors J K p P Q) else ∅
  have ce : IsClosed E := by
    unfold E
    split
    · exact envelope_closed _ _
    exact isClosed_empty
  have tk := v.1
  have out (i) (a : i ∈ marked J K p m P Q) :
      i ∉ closure Q ∧ f i ∉ F ∪ stillSet δ m ∪ E := by
    obtain ⟨⟨mi,j,mj,t,e⟩,sg⟩ := a
    have b : Bond J K p j i := ⟨v.2.1 _ (tk.last mj),v.2.1 _ (tk.first mi),e.symm,t⟩
    refine ⟨v.2.2 _ mi,not_or.mpr ⟨not_or.mpr ⟨(fr i mi j mj b sg).1,
      still_off w (tk.first mi) pos sg⟩,?_⟩⟩
    unfold E
    split
    case isTrue e =>
      subst m
      exact c.avoid v w ⟨⟨mi,j,mj,t,e⟩,sg⟩
    exact notMem_empty _
  obtain ⟨H,g⟩ := tk.submotion (S := marked J K p m P Q) w ((cf.union (still_closed _ _)).union ce) pos
    (fun _ a => tk.first a.1.1) out (c.groups v)
  have u : Cleared H f I P Q {y | Signed m y} F δ := by
    apply Partial.finish (S := marked J K p m P Q)
      {g with fixed := g.fixed.mono (subset_union_left.trans subset_union_left)}
    intro i mi j mj t e y
    have b := Bond.of_lower w (tk.first mi) (tk.last mj) (v.2.1 _ (tk.first mi))
      (v.2.1 _ (tk.last mj)) t e
    rw [w.fixed (tk.first mi)] at y
    exact ⟨⟨mi,j,mj,b.lt,b.same.symm⟩,y⟩
  refine ⟨H,u,?_,still_yields w (g.fixed.mono (subset_union_right.trans subset_union_left))⟩
  intro i mi j mj b n
  have z : ordinate J K p i ≠ 0 := fun e => n (.inl e)
  have plane : m = .plane := by cases m <;> first | rfl | exact (n (.inr rfl)).elim
  have m0 : (i,j) ∈ closure (ordinaryErrors J K p P Q) := subset_closure ⟨mi,mj,b,z⟩
  have fixed (x) (t : x ∈ traceOf f (ordinaryErrors J K p P Q)) (nz : x.2.2 ≠ 0) :
      (H : Strip → Strip) =ᶠ[𝓝 x] id := by
    filter_upwards [envelope_mem t nz] with y my
    exact g.fixed (.inr (by unfold E; rwa [ite_eq_left plane]))
  exact ⟨fixed _ (.inl ⟨(i,j),m0,rfl⟩) (by rw [w.fixed (tk.first mi)]; exact z),
    fixed _ (.inr ⟨(i,j),m0,rfl⟩) (by rw [w.fixed (tk.last mj)]; exact b.on.trans_ne z)⟩

end
end Tame.Level

end
