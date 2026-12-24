module

public import Intrexagon.RestoreSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q D V : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

theorem Restorable.uniform (a : Restorable f (Icc L R)
    (adverse f (Ioo l r) (wings L l r R)) F u M)
    (h : PairFrame f L l r R) (w : WeakErrors f (Icc L R) (Ioo l r) (wings L l r R))
    (nv : v ≠ u) (nl : v ≠ (M (f l)).2) (nr : v ≠ (M (f r)).2) :
    UniformAt (M ∘ f) (Icc L R) (adverse f (Ioo l r) (wings L l r R)) v := by
  have k := h.moved a.thin
  have ra (i) (m : i ∈ visits (M ∘ f) (Icc L R) v) :=
    k.rank_at m.1 (show i ≠ l from fun e => nl (e ▸ m.2.symm))
      (show i ≠ r from fun e => nr (e ▸ m.2.symm))
  have e : adverse f (Ioo l r) (wings L l r R) =
      adverse (M ∘ f) (Ioo l r) (wings L l r R) := by
    ext i j; simp only [adverse,Function.comp_apply,a.height]
  rw [e]
  refine local_uniform k.pieces (k.ranked (b := l) (.inl rfl)).split
    (fun i m => (ra i m).mono fun _ y => y.1) (fun i m => (ra i m).mono fun _ y => y.2) ?_
  intro i mi j mj l0 eq onv
  simp only [Function.comp_apply,a.height] at l0 eq onv
  obtain ⟨x,y⟩ := a.rigid (h.pieces.last mj) (h.pieces.first mi) ⟨mj,mi,l0⟩
    eq.symm (onv.trans_ne nv) h.cont
  rw [x.at_point (h.pieces.last mj),y.at_point (h.pieces.first mi)] at eq
  exact ParallelAt.framed (G := Homeomorph.refl _) (.inl ⟨y,x⟩) (w.cones _ mi _ mj l0 eq)

theorem JointData.clear_joint {B U : Set ℝ} (h : JointData J K p L l t r R r f)
    (cover : ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) r {r} ∅ B)
    (cl : IsClosed U) (base : ∀ i ∈ Icc L R, (f i).1 ∉ U) (pos : 0 < δ) :
    ∃ M, Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
        (wall (f r).2 δ ∪ Prod.fst ⁻¹' U) (f r).2 M ∧
      M (f r) = f r ∧ SingleJoint (M ∘ f) L l r R r ∧
      (∀ i ∈ Icc L R, (M (f i)).2 = (f r).2 → i ∉ B) ∧
      ∀ᶠ v in 𝓝 (f r).2, v ∈ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R) → v = (f r).2 := by
  let u := (f r).2
  let F := wall u δ ∪ (Prod.fst : Strip → ℝ) ⁻¹' U
  have cf : IsClosed F := (wall_closed _ _).union (cl.preimage continuous_fst)
  have free {g : ℝ → Strip} (e : ∀ i, (g i).1 = (f i).1)
      {v} (m : v ∈ ball u δ) : Clear.Free g (Icc L R) F v := by
    rintro i y (a|a)
    · exact a (by rw [y.2]; exact m)
    exact base i y.1 (by rw [← e i]; exact a)
  obtain ⟨A,a,q⟩ := h.exhaust cf (free (g := f) (fun _ => rfl) (mem_ball_self pos)) cover
  have frame := h.frame
  have weak := h.weak
  have fix := a.center
  let P := Ioo l r
  let Q := wings L l r R
  let S := adverse f P Q
  have k := frame.moved q.thin
  let X := closure (bad (A ∘ f) (Icc L R) S)
  let T : Set Z := {u,(A (f l)).2}
  have fin : T.Finite := (finite_singleton _).insert _
  have reg (v) (m : v ∉ T) : UniformAt (A ∘ f) (Icc L R) S v :=
    q.uniform frame weak (fun e => m (.inl e)) (fun e => m (.inr e)) (by
      rw [fix]; exact fun e => m (.inl e))
  have c : IsCompact X := compact_bad isCompact_Icc k.cont _
  have rel : adverse (A ∘ f) P Q = S := by
    ext i j; simp only [S,adverse,Function.comp_apply,q.height]
  have eq : bad (A ∘ f) (Icc L R) S = ErrorFootprint (A ∘ f) P Q := by
    rw [← rel,adverse_bad k.pieces]
  have thin : Graph.Thin (bad (A ∘ f) (Icc L R) S) := by
    rw [eq]
    obtain ⟨Y,y,v⟩ := thin_join (show Graph.Thin ({u} : Set Z) from
      ⟨fun _ => {u},fun _ => ⟨isCompact_singleton,isTotallyDisconnected_singleton⟩,
        subset_iUnion (fun _ : ℕ => {u}) 0⟩) weak.small
    exact ⟨Y,y,(q.footprint frame.pieces).trans (by rw [← singleton_union]; exact v)⟩
  have disc := thin_closure isCompact_Icc k.cont thin fin reg
  have n : u ≠ (A (f l)).2 := fun y => frame.gap.ne
    (h.joint.only l (.inl rfl) (a.fiber l frame.cuts.1 y.symm).1)
  obtain ⟨V,o,m,sub,front⟩ := quiet_window (u := u) c disc
    (isOpen_ball.inter (isClosed_singleton (x := (A (f l)).2)).isOpen_compl)
    ⟨mem_ball_self pos,n⟩
  have offer : Offers X (V \ {u}) (Sweeps (A ∘ f) (Icc L R) S F) := by
    intro v p
    have avoid : v ∉ T := fun y => y.elim (fun s => p.2.2 s) (fun s => (sub p.2.1).2 s)
    have fr := free (g := A ∘ f) (fun i => q.height (f i)) (sub p.2.1).1
    obtain ⟨ρ,r,w⟩ := (reg v avoid).sweep k.whole k.cont k.inj (k.thin _) cf fr thin
    exact ⟨ball v ρ,ball_mem_nhds _ r,fun D op d K ck j => w K D ck j op d⟩
  obtain ⟨D,s,M,b,trim⟩ := trim_sweep c disc o front offer k.cont
  have x := q.swept frame.cont ordConnected_Icc b trim
  have same : (A.trans M) (f r) = f r := by
    rw [Homeomorph.trans_apply,b.outside _ (fun v => (s v).2 (congrArg Prod.snd fix)),fix]
  have kept (i) (mi : i ∈ Icc L R) (t : ((A.trans M) (f i)).2 = u) :
      (f i).2 = u ∧ i ∉ B := by
    have n : (M (A (f i))).2 ∉ D := fun v => (s v).2 t
    rw [Homeomorph.trans_apply,b.outside _ (fun y => n ((stays_in_patch b.outside).mpr y))] at t
    exact a.fiber i mi t
  refine ⟨_,x,same,⟨frame.cuts.2,?_⟩,fun i m v => (kept i m v).2,?_⟩
  · intro i mi y
    simp only [Function.comp_apply,same] at y
    exact h.joint.only _ mi (kept i (frame.ranked mi).mb y).1
  have eq' : ErrorFootprint ((A.trans M) ∘ f) P Q = bad (M ∘ (A ∘ f)) (Icc L R) S := by
    have l : S = adverse ((A.trans M) ∘ f) P Q := by
      ext i j; simp only [S,adverse,Function.comp_apply,x.height]
    rw [l]
    exact (adverse_bad (frame.moved x.thin).pieces).symm
  filter_upwards [o.mem_nhds m] with v mv y
  have w := b.reduces (eq' ▸ y)
  exact by_contra fun n => w.2 ⟨subset_closure w.1,mv,n⟩

structure OuterClean (g : ℝ → Strip) (L l r R z : ℝ) : Prop where
  frame : PairFrame g L l r R
  joint : SingleJoint g L l r R r
  high : (g r).1 < z
  low : ∀ j ∈ wings L l r R, (g j).2 = (g r).2 → z < (g j).1
  clear : ∀ᶠ v in 𝓝 (g r).2, v ∈ ErrorFootprint g (Ioo l r) (wings L l r R) → v = (g r).2

theorem JointData.clean_outer (h : JointData J K p L l t r R r f)
    (e : OuterWeak J K p L l r R) (base : ∀ i ∈ Icc L R, a < (f i).1) (pos : 0 < δ) :
    ∃ M z, Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (fence (f r).2 δ a) (f r).2 M ∧ M (f r) = f r ∧ OuterClean (M ∘ f) L l r R z := by
  obtain ⟨z,p,d⟩ := h.outer_zone e
  obtain ⟨M,x,same,only,out,clear⟩ := h.clear_joint (h.removable_cover h.joint d)
    (isClosed_Iic (a := a)) (fun i m => (base i m).not_ge) pos
  refine ⟨M,z,x,same,h.frame.moved x.thin,only,?_,?_,?_⟩
  · rwa [Function.comp_apply,same]
  · intro i mi y
    simp only [Function.comp_apply,same] at y
    rw [Function.comp_apply,x.height]
    exact lt_of_not_ge fun l => out i (h.frame.pieces.last mi) y ⟨mi,l⟩
  simpa only [Function.comp_apply,same] using clear

end
end Tame.Level

end
