module
public import EdgeLink

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Metric Function unitInterval
noncomputable section

def loopEq (b : Bool) (x y : I) : Prop :=
  x = y ∨ b = true ∧ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)

def arc (x : I) : ↥upperPlane.unit :=
  ⟨(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|)), by
    have hx := x.property.1
    have hy := x.property.2
    change 0 ≤ min 1 (2-|4*x.val-2|) ∧
      ‖(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|))‖ = 1
    rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs]
    have ub : |4*x.val-2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨le_min (by norm_num) (by linarith),?_⟩
    rw [abs_of_nonneg (le_min (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ 2 - |4*x.val-2| by linarith))]
    rcases le_total (4*x.val-2) (-1) with h|h
    · rw [min_eq_right (by linarith : 4*x.val-2 ≤ 1),max_eq_left h,abs_neg,abs_one,max_eq_left (min_le_left _ _)]
    rcases le_total (4*x.val-2) 1 with u|u
    · have m := abs_le.mpr ⟨h,u⟩
      rw [min_eq_right u,max_eq_right h,min_eq_left (by linarith : 1 ≤ 2-|4*x.val-2|),max_eq_right m]
    rw [min_eq_left u,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_one,max_eq_left (min_le_left _ _)]⟩

theorem arc_eq (x y : I) : arc x = arc y ↔ loopEq false x y := by
  have inv (t : I) : (arc t).val.1 * (2 - (arc t).val.2) = 4*t.val-2 := by
    simp only [arc]
    rcases le_total (4*t.val-2) (-1) with h|h
    · rw [min_eq_right (by linarith : 4*t.val-2 ≤ 1),max_eq_left h,abs_of_nonpos (by linarith),
        min_eq_right (by linarith)]
      ring
    rcases le_total (4*t.val-2) 1 with u|u
    · rw [min_eq_right u,max_eq_right h,min_eq_left (by have := abs_le.mpr ⟨h,u⟩; linarith)]
      ring
    rw [min_eq_left u,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg (by linarith),
        min_eq_right (by linarith)]
    ring
  simp only [loopEq,Bool.false_eq_true,false_and,or_false]
  refine ⟨fun h => Subtype.ext ?_,congrArg arc⟩
  have := inv x
  rw [h,inv] at this
  linarith

theorem arc_end (t : I) : (arc t).val.2 = 0 ↔ t = 0 ∨ t = 1 := by
  simp only [arc,Subtype.ext_iff]
  change _ ↔ t.val = 0 ∨ t.val = 1
  have := t.property.1
  have := t.property.2
  grind

theorem arc_surj : Surjective arc := by
  rintro ⟨⟨x,y⟩,h⟩
  change 0 ≤ y ∧ ‖(x,y)‖ = 1 at h
  rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases h with ⟨hy,h⟩
  have xy : (-1 ≤ x ∧ x ≤ 1 ∧ y = 1) ∨ (x = -1 ∧ y ≤ 1) ∨ (x = 1 ∧ y ≤ 1) := by
    rw [abs_of_nonneg hy] at h
    obtain ⟨a,b⟩ := max_le_iff.mp h.le
    rcases le_total |x| y with e|e
    · exact .inl ⟨(abs_le.mp a).1,(abs_le.mp a).2,(max_eq_right e).symm.trans h⟩
    rcases le_total 0 x with hx|hx
    · exact .inr (.inr ⟨(abs_of_nonneg hx).symm.trans ((max_eq_left e).symm.trans h),b⟩)
    exact .inr (.inl ⟨by rw [max_eq_left e,abs_of_nonpos hx] at h; linarith,b⟩)
  rcases xy with ⟨a,b,c⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨⟨(x+2)/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*((x+2)/4)-2 = x by ring,min_eq_right b,max_eq_right a,min_eq_left (by have := abs_le.mpr ⟨a,b⟩; linarith)]
    exact ⟨rfl,c.symm⟩
  · refine ⟨⟨y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*(y/4)-2 = y-2 by ring,min_eq_right (by linarith : y-2 ≤ 1),max_eq_left (by linarith : y-2 ≤ -1),abs_of_nonpos (by linarith),min_eq_right (by linarith)]
    exact ⟨a.symm,by ring⟩
  · refine ⟨⟨1-y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*(1-y/4)-2 = 2-y by ring,min_eq_left (by linarith : 1 ≤ 2-y),max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg (by linarith),min_eq_right (by linarith)]
    exact ⟨a.symm,by ring⟩

end
end WeakSakuma.Frontier
