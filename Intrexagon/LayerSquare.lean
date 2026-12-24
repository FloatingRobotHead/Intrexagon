module

public import Intrexagon.SlopeTorus
public import Intrexagon.BetweenParam

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {x y : R3} {u v z : Plane} {t : T} {a b r : ℝ}
variable {m : ℤ} {e : Plane → R3} {k l : ℝ}

abbrev spanI := Icc (-1:ℝ) 1
def leaf (k r : ℝ) : Plane :=
  (k + (1-2*r)*(1-|k|),k - (1-2*r)*(1-|k|))

theorem leaf_bounds (n : k ∈ spanI) (h : r ∈ times) : leaf k r ∈ slab := by
  have v : |1-2*r| ≤ 1 := abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have w : |(1-2*r)*(1-|k|)| ≤ 1-|k| := by
    have u := sub_nonneg.mpr (abs_le.mpr n)
    rw [abs_mul,abs_of_nonneg u]
    exact mul_le_of_le_one_left u v
  change ‖leaf k r‖ ≤ 1
  rw [leaf,diagonal_norm]
  exact (add_le_add le_rfl w).trans (add_sub_cancel ..).le

theorem leaf_eq : leaf k a = leaf l b ↔ k = l ∧ (a = b ∨ |k| = 1) := by
  constructor
  · intro e
    have x := (Prod.mk.inj e).1
    have p := congrArg (fun z => (z.1+z.2)/2) e
    simp only [leaf,diagonal_center] at p
    subst l
    refine ⟨rfl,or_iff_not_imp_right.mpr fun h => ?_⟩
    have n := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h)) (add_left_cancel x)
    exact mul_left_cancel₀ two_ne_zero (sub_right_inj.mp n)
  rintro ⟨rfl,rfl|h⟩
  · rfl
  simp [leaf,h]

theorem leaf_covers (h : z ∈ slab) : ∃ k ∈ spanI, ∃ r ∈ times, leaf k r = z := by
  obtain ⟨k,v,rfl⟩ := diagonal_coords z
  change ‖(k+v,k-v)‖ ≤ 1 at h
  rw [diagonal_norm] at h
  have m : |v| ≤ 1-|k| := le_sub_iff_add_le'.mpr h
  have n : k ∈ spanI := abs_le.mp (sub_nonneg.mp ((abs_nonneg v).trans m))
  have j : ∃ r ∈ times, (1-2*r)*(1-|k|) = v := by
    have c : Continuous (fun r : ℝ => (1-2*r)*(1-|k|)) := by fun_prop
    apply intermediate_value_Icc' zero_le_one c.continuousOn
    norm_num
    simpa using abs_le.mp m
  obtain ⟨r,i,l⟩ := j
  exact ⟨k,n,r,i,by rw [leaf,l]⟩

theorem leaf_ends (i : k ∈ spanI) :
    leaf k 0 = rim (modOne ((3+k)/4)) ∧ leaf k 1 = rim (modOne ((1-k)/4)) := by
  obtain ⟨a,b,c,d⟩ := square_times (abs_le.mpr i)
  rw [show rim (modOne ((3+k)/4)) = squareParam _ from square_apply b,
    show rim (modOne ((1-k)/4)) = squareParam _ from square_apply a,c,d]
  norm_num [leaf,sub_eq_add_neg,add_comm]

end
end Tame.Subdivision

end
