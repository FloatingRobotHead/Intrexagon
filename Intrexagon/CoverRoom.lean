module

public import Intrexagon.CoverFence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {u v : Z}

def AtFiber (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (I : Set ℝ) (u : Z) :=
  ∀ i ∈ visits f I u, f =ᶠ[𝓝[I] i] Chord.image J K p

theorem OriginalOver.fiber (o : OriginalOver J K p f I u) : AtFiber J K p f I u :=
  fun i m => o i m.1 (.inl m.2)

theorem AtFiber.here (o : AtFiber J K p f I u) (m : i ∈ visits f I u) :
    f i = Chord.image J K p i := (o _ m).self_of_nhdsWithin m.1

theorem AtFiber.near (o : AtFiber J K p f I u) (c : ContinuousOn f I)
    (k : IsCompact I) :
    ∀ᶠ v in 𝓝 u, ∀ j ∈ I, (f j).2 = v → f j = Chord.image J K p j := by
  obtain ⟨ρ,pos,y⟩ := Tip.localize (p := fun j => f j = Chord.image J K p j) k c.snd
    (fun i mi e => o i ⟨mi,e⟩)
  filter_upwards [ball_mem_nhds u pos] with v m j mj e
  exact y j mj (by rw [e]; exact m)

theorem free_window (h : Pieces f I P Q) (mi : i ∈ P) (n : i ∉ closure Q) :
    ∃ ρ > 0, ∀ j ∈ Q, dist (f j).2 (f i).2 < ρ → (f j).1 ≤ (f i).1 + ρ →
      (f j).1 < (f i).1 - ρ := by
  have inc := closure_minimal h.last h.comp.isClosed
  have k := (h.comp.of_isClosed_subset isClosed_closure inc).image_of_continuousOn (h.cont.mono inc)
  have out : f i ∉ f '' closure Q := by
    rintro ⟨j,v,e⟩
    exact n ((h.inj (inc v) (h.first mi) e) ▸ v)
  obtain ⟨ρ,pos,r⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.isClosed.isOpen_compl.mem_nhds out)
  refine ⟨ρ,pos,?_⟩
  intro j mj d a
  by_contra! b
  have q : f j ∈ closedBall (f i) ρ := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,d.le⟩
  exact r q (mem_image_of_mem _ (subset_closure mj))

variable {L l r R w : ℝ}

theorem CoveredSide.protect (pr : CoveredSide J K p P Q)
    (h : MiddleData J K p L l t r R f) (o : AtFiber J K p f (Icc L R) u)
    (xy : x < y) (sub : Icc x y ⊆ P)
    (low : ∀ᶠ v in 𝓝 u, ∀ j ∈ wings L l r R, (f j).1 ≤ a → (f j).2 = v → j ∈ Q)
    (higher : ∀ᶠ v in 𝓝 u, ∀ j ∈ wings L l r R, (f j).1 ≤ a → (f j).2 = v →
      ∀ i ∈ Icc x y, (f j).1 < alt J K p i) :
    Shield f (wings L l r R) u a (body J K p x y) := by
  filter_upwards [low,higher,o.near h.frame.cont isCompact_Icc] with v safe cond orig j mj l0 e
  have s := orig j (h.frame.pieces.last mj) e
  have p0 : proj J K p j = v := (congrArg Prod.snd s).symm.trans e
  rw [← p0]
  exact pr x y xy sub j (safe j mj l0 e)
    (fun i k => (congrArg Prod.fst s).symm.trans_lt (cond j mj l0 e _ k))

theorem CoveredSide.hull (pr : CoveredSide J K p P Q)
    (h : MiddleData J K p L l t r R f) (o : AtFiber J K p f (Icc L R) u)
    (mi : i ∈ Ioo l r) (e : (f i).2 = u) (cc : OrdinaryContact J K p f (Icc L R) i j)
    (ib : i ≠ b) (win : P ∈ 𝓝 i)
    (low : ∀ᶠ v in 𝓝 u, ∀ j ∈ wings L l r R, (f j).1 ≤ w → (f j).2 = v → j ∈ Q) :
    ∃ H a, Convex ℝ H ∧ (interior H).Nonempty ∧ u ∈ H ∧ (f i).1 < a ∧
      Shield f (wings L l r R) u (min a w) H ∧
      ∀ᶠ j in 𝓝[Icc L R] i, j ∈ Ioo l r ∧ (f j).2 ∈ H ∧
        H ⊆ nearbyHull (proj J K p) (Ioo l r) b j := by
  have tk := h.frame.pieces
  have n : i ∉ closure (wings L l r R) := fun ci =>
    (closed_wings ci).elim (fun z => mi.1.not_ge z.2) (fun z => mi.2.not_ge z.1)
  obtain ⟨η,pos,avoid⟩ := free_window tk mi n
  have ai : (f i).1 = alt J K p i := congrArg Prod.fst (o.here ⟨tk.first mi,e⟩)
  have ht : ∀ᶠ s in 𝓝 i, (f i).1 - η < alt J K p s :=
    (alt_ct cc.aligned.high).eventually (lt_mem_nhds ((sub_lt_self _ pos).trans_eq ai))
  obtain ⟨x,y,xy,inc,big,touch,ne⟩ := cc.hull tk h.target (Subset.refl _) h.dust h.survey.lines ib
    (inter_mem ht (inter_mem win (isOpen_Ioo.mem_nhds mi))) (fun _ v => v.2.2)
  refine ⟨body J K p x y,(f i).1+η,convex_convexHull ℝ _,big,e ▸ touch,
    lt_add_of_pos_right _ pos,?_,ne⟩
  apply pr.protect h o xy (fun _ v => (inc v).2.1)
  · exact low.mono fun _ ok j mj l0 => ok j mj (l0.trans (min_le_right _ _))
  filter_upwards [ball_mem_nhds u pos] with v m j mj l0 eq i' k'
  have lt := avoid j mj (by rw [eq,e]; exact m) (l0.trans (min_le_left _ _))
  exact lt.trans (inc k').1

end
end Tame.Level

end
