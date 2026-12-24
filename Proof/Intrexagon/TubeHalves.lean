module

public import Intrexagon.TubeBall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v t l r : ℝ} {e : Plane → R3}
open Tame.Cut
open Poly Square
variable {x y : R3}
open WeakSakuma.Radial
variable {z : Plane}

def east (x : R3) : Domain := (modOne ((1-x.1)/4),x.2)
def west (x : R3) : Domain := (modOne ((3+x.1)/4),x.2)
theorem east_cont : Continuous east := modOne_cont.comp
  ((continuous_const.sub continuous_fst).div_const _) |>.prodMk continuous_snd
theorem west_cont : Continuous west := modOne_cont.comp
  ((continuous_const.add continuous_fst).div_const _) |>.prodMk continuous_snd

theorem box_iff : x ∈ box ↔ (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ x.2 ∈ slab := by
  simp [box,Prod.norm_def,Real.norm_eq_abs,abs_le,slab]
theorem core_iff : x ∈ Banks.core ↔ (-1 < x.1 ∧ x.1 < 1) ∧ x.2 ∈ Poly.inner := by
  simp [Banks.core,Prod.norm_def,Real.norm_eq_abs,abs_lt,Poly.inner]
theorem cube_box : cube ⊆ box := sphere_subset_closedBall

theorem east_bounds (ha : 0 ≤ a) (hb : a ≤ 1/2) : -1 ≤ 1-4*a ∧ 1-4*a ≤ 1 :=
  ⟨(show (-1:ℝ) ≤ 1-4*(1/2) by norm_num).trans
     (sub_le_sub_left (mul_le_mul_of_nonneg_left hb (by norm_num)) 1),sub_le_self _ (mul_nonneg (by norm_num) ha)⟩

theorem west_bounds (ha : 1/2 ≤ a) (hb : a ≤ 1) : -1 ≤ 4*a-3 ∧ 4*a-3 ≤ 1 :=
  ⟨(show (-1:ℝ) ≤ 4*(1/2)-3 by norm_num).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left ha (by norm_num)) _),
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)) 3).trans
      (by norm_num)⟩

theorem east_back (a : ℝ) (z : Plane) : east (1-4*a,z) = (modOne a,z) := by
  simp only [east,sub_sub_cancel,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem west_back (a : ℝ) (z : Plane) : west (4*a-3,z) = (modOne a,z) := by
  simp only [west,add_sub_cancel,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem halves (x : Domain) (m : x ∈ Tube) : x ∈ east '' box ∪ west '' box := by
  let t := AddCircle.equivIco (1:ℝ) 0 x.1
  have b : t.val ∈ Ico (0:ℝ) 1 := by simpa using t.property
  have u : (modOne t.val,x.2) = x :=
    Prod.ext ((AddCircle.equivIco (1:ℝ) 0).symm_apply_apply x.1) rfl
  rcases le_total t.val (1/2) with l|l
  · exact .inl ⟨(1-4*t.val,x.2),box_iff.mpr ⟨east_bounds b.1 l,m⟩,(east_back _ _).trans u⟩
  exact .inr ⟨(4*t.val-3,x.2),box_iff.mpr ⟨west_bounds l b.2.le,m⟩,(west_back _ _).trans u⟩

theorem tube_eq : Tube = east '' box ∪ west '' box :=
  Subset.antisymm (fun x => halves x) (union_subset
    (image_subset_iff.mpr fun _ h => (box_iff.mp h).2)
    (image_subset_iff.mpr fun _ h => (box_iff.mp h).2))

theorem east_range (m : x ∈ box) : (1-x.1)/4 ∈ Ico (0:ℝ) (0+1) :=
  ⟨div_nonneg (sub_nonneg.mpr (box_iff.mp m).1.2) (by norm_num),
    (div_le_div_of_nonneg_right (sub_le_sub_left (box_iff.mp m).1.1 1)
      (by norm_num : (0:ℝ) ≤ 4)).trans_lt (by norm_num)⟩

theorem west_range (m : x ∈ box) : (3+x.1)/4 ∈ Ioc (0:ℝ) (0+1) :=
  ⟨div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3 + -1)
    (add_le_add_right (box_iff.mp m).1.1 _)) (by norm_num),
    (div_le_div_of_nonneg_right (add_le_add_right (box_iff.mp m).1.2 3)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)⟩

theorem east_fit : Fit east box (east '' box) := by
  apply Fit.inclusion east_cont.continuousOn
  intro x m y n e
  have a := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (east_range m)
    (east_range n)).mp (Prod.mk.inj e).1
  exact Prod.ext (sub_right_injective ((div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp a))
    (Prod.mk.inj e).2

theorem west_fit : Fit west box (west '' box) := by
  apply Fit.inclusion west_cont.continuousOn
  intro x m y n e
  have a := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ)) (west_range m)
    (west_range n)).mp (Prod.mk.inj e).1
  exact Prod.ext (add_left_cancel ((div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp a))
    (Prod.mk.inj e).2

theorem shared (p : |r| = 1) (z : Plane) : east (r,z) = west (r,z) := by
  rcases (abs_eq one_pos.le).mp p with h|h
  · rw [h,east,west]
    norm_num
    simpa using (modOne_integer 1).symm
  rw [h,east,west]
  norm_num

theorem ends_only (m : x ∈ box) (n : y ∈ box) (e : east x = west y) :
    x = y ∧ (x.1 = 1 ∨ x.1 = -1) := by
  obtain ⟨a,b⟩ := (box_iff.mp m).1
  have h : x.1 = 1 ∨ x.1 = -1 := by
    rcases b.eq_or_lt with r|r
    · exact .inl r
    right
    have k : (1-x.1)/4 ∈ Ioc (0:ℝ) (0+1) :=
      ⟨div_pos (sub_pos.mpr r) (by norm_num),(east_range m).2.le⟩
    have t := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ)) k
      (west_range n)).mp (Prod.mk.inj e).1
    have w := (div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp t
    linarith only [w,a,(box_iff.mp n).1.1]
  exact ⟨west_fit.inj m n ((shared ((abs_eq zero_le_one).mpr h) x.2).symm.trans e),h⟩

end
end Tame.Subdivision

end
