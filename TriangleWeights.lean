module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set

theorem fraction {y f t : ℝ} (lo : f < y) (hi : y < t) :
    ∃ b : ℝ, b ∈ Ioo (0:ℝ) 1 ∧ b*t+(1-b)*f=y := by
  have m := Ioo_subset_openSegment (show y ∈ Ioo f t from ⟨lo,hi⟩)
  rw [openSegment_eq_image] at m
  obtain ⟨b,hb,e⟩ := m
  exact ⟨b,hb,(add_comm ..).trans e⟩

theorem zero_fraction {u v : ℝ} (opp : u*v < 0) :
    ∃ q : ℝ, q ∈ Ioo (0:ℝ) 1 ∧ (1-q)*u+q*v=0 := by
  rcases mul_neg_iff.mp opp with ⟨hu,hv⟩|⟨hu,hv⟩
  · obtain ⟨q,hq,e⟩ := fraction hv hu
    exact ⟨1-q,⟨sub_pos.mpr hq.2,sub_lt_self _ hq.1⟩,by rwa [sub_sub_cancel]⟩
  obtain ⟨q,hq,e⟩ := fraction hu hv
  exact ⟨q,hq,by rwa [add_comm]⟩

end Tame.Triangle

end
