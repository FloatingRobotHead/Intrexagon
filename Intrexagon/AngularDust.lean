module

public import Intrexagon.AngularShadow
public import Intrexagon.CleanPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {a b i k x y u w r s L : ℝ} {I D F : Set ℝ}
open Graph Level
variable {q : D} {F₀ : View.Form}

theorem Unconfined.off (u : Unconfined K D) (n : F₀ ≠ 0) (b : ℝ) :
    ¬ ∀ᶠ x : D in 𝓝 q, F₀ (K.curve x) = b := by
  intro e
  obtain ⟨Q,s,o,m⟩ := mem_nhds_iff.mp e
  obtain ⟨i,y,n⟩ := u Q o ⟨q,m⟩ F₀ n b
  exact n (s y)

theorem Unconfined.miss (u : Unconfined K D)
    (h : Typical J K (Subtype.val : D → ℝ) q) (P : Set Space) (m : P ∈ planes K) :
    K.curve q ∉ P := by
  intro a
  have g := h.plane _ m a
  obtain ⟨F,b,_,x,rfl,l,_⟩ := m
  have n : F ≠ 0 := by rintro rfl; simp at l
  exact u.off n b g

theorem Unconfined.sparse (u : Unconfined K D) (f : Faithful J)
    (h : Typical J K (Subtype.val : D → ℝ) q) : SparsePlane J K q := by
  apply h.small f continuous_subtype_val
  · exact fun _ _ _ _ _ _ _ a => (u.miss h _ a rfl).elim
  intro i m hi
  exact (hi.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne m

theorem Unconfined.constrained (u : Unconfined K D) (f : Faithful J) :
    Constrained J (K.curve ∘ (Subtype.val : D → ℝ)) := by
  intro q a b c e
  by_contra! z
  have ne : a ≠ 0 ∨ c ≠ 0 := or_iff_not_imp_left.mpr fun n => z (not_not.mp n)
  let G := a • J.X + b • J.Y - c • J.L
  have n : G ≠ 0 := coeff_ne f (ne.imp_right Or.inr)
  apply u.off (q := q) n (G (K.curve q))
  filter_upwards [e] with i h
  exact sub_eq_zero.mp ((map_sub G _ _).symm.trans h)

end
end Tame.Angle

end
