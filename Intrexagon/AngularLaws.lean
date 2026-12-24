module

public import Intrexagon.AngularHeights
public import Intrexagon.OrdinaryLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a b c i k x y z v w r s L : ℝ} {D V : Set ℝ} {C : Set Pt}
open Graph Level

theorem World.misses (v : World J K t D C) (a x y w : ℝ) (nz : a ≠ 0 ∨ x ≠ 0) :
    Dense {q : D | a * J.X (K.curve q) - x * J.L (K.curve q) - y * J.Y (K.curve q) ≠ w} := by
  have g : Constrained J (K.curve ∘ (Subtype.val : D → ℝ)) := by
    rcases v.aligned.2 with flat|u
    · exact constrained_flat v.faithful v.escapes fun i j => flat i i.property j j.property
    exact u.constrained v.faithful
  intro q
  apply mem_closure_iff_frequently.mpr
  by_contra h
  have e : ∀ᶠ r : D in 𝓝 q, a * J.X (K.curve r) - x * J.L (K.curve r) - y * J.Y (K.curve r) = w :=
    (not_frequently.mp h).mono fun _ r => not_not.mp r
  have z := g q a (-y) x (by
    filter_upwards [e] with i hi
    simp only [Function.comp_apply,map_sub]
    linear_combination hi - e.self_of_nhds)
  exact nz.elim (· z.1) (· z.2)

theorem World.laws (v : World J K t D C) :
    ∀ᶠ q : D in residual D, OrdinaryLaws J K q := by
  have l := J.L.continuous.comp K.continuous
  have h := rational_generic (C := D) (J.X.continuous.comp K.continuous) l (by
    intro w
    simpa only [value,Function.comp_apply,one_mul,zero_mul,sub_zero,sub_ne_zero] using
      v.misses 1 w.1 0 w.2 (.inl one_ne_zero))
  have d := rational_generic (C := D) l (J.Y.continuous.comp K.continuous) (by
    intro w
    simpa only [value,Function.comp_apply,zero_mul,neg_one_mul,zero_sub,neg_neg,sub_ne_zero] using
      v.misses 0 (-1) w.1 w.2 (.inr (neg_ne_zero.mpr one_ne_zero)))
  have a : ∀ᶠ q : D in residual D, Avoid J K q q := avoid_generic (by
    intro x y w
    simpa only [one_mul] using v.misses 1 x y w (.inl one_ne_zero))
  filter_upwards [h,d,a] with q s u av
  exact (Listed.lines ⟨s,fun _ => u⟩ v.faithful av).ordinary

end
end Tame.Angle

end
