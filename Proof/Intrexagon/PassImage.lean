module

public import Intrexagon.CutMerge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f : R3 → ℝ} {a b e : Plane → R3}
variable {z w : R3}

theorem send_sign (E : R3 ≃ₜ R3) (h : Signed S f x) :
    Signed (E '' S) (f ∘ E.symm) (E x) := by
  have m := E.continuous.tendsto x
  constructor
  · rintro ⟨z,j,e⟩
    have n := E.injective e
    subst z
    obtain ⟨a,b,c⟩ := h.1 j
    exact ⟨by simpa only [comp_apply,E.symm_apply_apply] using a,
      m.frequently (by simpa only [comp_apply,E.symm_apply_apply] using b),
      m.frequently (by simpa only [comp_apply,E.symm_apply_apply] using c)⟩
  intro n
  obtain ⟨a,b⟩ := h.2 (fun j => n ⟨_,j,rfl⟩)
  simp only [comp_apply,E.symm_apply_apply]
  have t : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by simpa using E.symm.continuous.tendsto (E x)
  exact ⟨a,t.eventually b⟩

theorem send_near (E : R3 ≃ₜ R3) (h : Nearby S f x) :
    Nearby (E '' S) (f ∘ E.symm) (E x) := by
  have t : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by simpa using E.symm.continuous.tendsto (E x)
  filter_upwards [t.eventually h] with y i
  simpa only [E.apply_symm_apply] using send_sign E i

theorem Passage.image (p : Passage K S x) (E : R3 ≃ₜ R3) :
    Passage (E '' K) (E '' S) (E x) := by
  obtain ⟨f,h,a,b⟩ := p.change
  have m := E.continuous.tendsto x
  refine ⟨mem_image_of_mem E p.knot,mem_image_of_mem E p.sheet,f ∘ E.symm,send_near E h,
    m.frequently (a.mono ?_),m.frequently (b.mono ?_)⟩
  all_goals
    rintro y ⟨i,j⟩
    exact ⟨mem_image_of_mem E i,by simpa only [comp_apply,E.symm_apply_apply] using j⟩

theorem Through.image (p : Through K S x y) (E : R3 ≃ₜ R3) (r : Round (E '' S)) :
    Through (E '' K) (E '' S) (E x) (E y) := by
  refine ⟨r,E.injective.ne p.ne,p.first.image E,p.last.image E,?_⟩
  rintro _ ⟨z,h,rfl⟩ ⟨w,t,e⟩
  have m := E.injective e
  subst w
  exact (p.only z h t).imp (congrArg E) (congrArg E)

theorem norm_sign (x : R3) : Signed cube (fun y => dir (‖y‖ - 1)) x := by
  have m : x ∈ cube ↔ ‖x‖ = 1 := by rw [mem_sphere,dist_zero_right]
  constructor
  · intro n
    have e := m.mp n
    have t : Tendsto (fun r : ℝ => r • x) (𝓝 1) (𝓝 x) := by
      have c : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
      simpa only [one_smul] using c.tendsto (1:ℝ)
    refine ⟨by simp only [e,sub_self,dir_zero],t.frequently ?_,t.frequently ?_⟩
    · refine (frequently_gt_nhds _).mono ?_
      intro r h
      simp only [norm_smul,e,mul_one,Real.norm_of_nonneg (show 0 ≤ r by linarith)]
      exact dir_pos (by linarith)
    refine ((frequently_lt_nhds _).and_eventually (lt_mem_nhds zero_lt_one)).mono ?_
    rintro r ⟨h,l⟩
    simp only [norm_smul,e,mul_one,Real.norm_of_nonneg l.le]
    exact dir_neg (by linarith)
  intro n
  rcases lt_or_gt_of_ne (mt m.mpr n) with l|l
  · have h := dir_neg (sub_neg.mpr l)
    refine ⟨Or.inr h,?_⟩
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds l)] with y k
    exact (dir_neg (sub_neg.mpr k)).trans h.symm
  have h := dir_pos (sub_pos.mpr l)
  refine ⟨Or.inl h,?_⟩
  filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds l)] with y k
  exact (dir_pos (sub_pos.mpr k)).trans h.symm

end
end Tame.Cut

end
