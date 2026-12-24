module

public import Intrexagon.Generic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Placed Set
noncomputable section

def Frame (J : Camera) : Space →ₗ[ℝ] ℝ × ℝ × ℝ :=
  J.L.toLinearMap.prod (J.X.toLinearMap.prod J.Y.toLinearMap)

theorem dimension : Module.finrank ℝ Space = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
  simp [Space,Module.finrank_prod]

theorem full_frame {J : Camera} {n v : Space}
    (yv : J.Y v = 0) (yn : J.Y n = 0) (ny : J.Y ≠ 0)
    (lv : J.L v = 1) (ln : J.L n = 0) (xn : J.X n = 1) : Faithful J := by
  obtain ⟨w,hw⟩ : ∃ w, J.Y w ≠ 0 := by
    by_contra! a
    exact ny (ContinuousLinearMap.ext a)
  have onto : Function.Surjective (Frame J) := by
    rintro ⟨a,b,c⟩
    let w' := (c / J.Y w) • w
    have cw : J.Y w' = c := by simp [w',hw]
    let v' := w' + (a-J.L w') • v
    have hv : J.L v' = a := by simp [v',lv]
    have cv : J.Y v' = c := by simp [v',yv,cw]
    refine ⟨v' + (b-J.X v') • n,?_⟩
    simp [Frame,hv,cv,yn,ln,xn]
  have inj : Function.Injective (Frame J) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mpr onto
  intro i li xi yi
  apply inj
  simp [Frame,li,xi,yi]

theorem normalized {V : Submodule ℝ Space} {v : Space} (h : v ∉ V) :
    ∃ L : View.Form, L v = 1 ∧ ∀ n ∈ V, L n = 0 := by
  obtain ⟨f,ne,sub⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨(f v)⁻¹ • f.toContinuousLinearMap,?_,?_⟩
  · exact inv_mul_cancel₀ ne
  intro n m
  change (f v)⁻¹ * f n = 0
  rw [show f n = 0 from sub m,mul_zero]

theorem choose_camera {v n : Space} (nn : n ≠ 0) (nv : v ∉ Submodule.span ℝ {n})
    {Y : View.Form} (yv : Y v = 0) (yn : Y n = 0) (ny : Y ≠ 0) :
    ∃ J : Camera, J.Y = Y ∧ J.L v = 1 ∧ J.L n = 0 ∧ J.X n = 1 ∧ Faithful J := by
  obtain ⟨L,lv,kill⟩ := normalized nv
  obtain ⟨X,xn,_⟩ := normalized (V := ⊥) (v := n) (by simpa using nn)
  have ln := kill n (Submodule.subset_span (mem_singleton n))
  exact ⟨⟨L,X,Y⟩,rfl,lv,ln,xn,full_frame (v := v) (n := n) yv yn ny lv ln xn⟩

theorem normal_two (v n : Space) :
    ∃ Y : View.Form, Y v = 0 ∧ Y n = 0 ∧ Y ≠ 0 := by
  classical
  have lt : Submodule.span ℝ ({v,n} : Set Space) ≠ ⊤ := by
    have sz : ({v,n} : Set Space).toFinset.card ≤ 2 := by
      by_cases e : v = n
      · simp [e]
      simp [e]
    have aux := (finrank_span_le_card (R := ℝ) ({v,n} : Set Space)).trans sz
    intro eq
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at aux
    contradiction
  rw [ne_eq,Submodule.eq_top_iff'] at lt
  push Not at lt
  obtain ⟨w,off⟩ := lt
  obtain ⟨Y,yw,k⟩ := normalized off
  refine ⟨Y,k _ (Submodule.subset_span (by simp)),k _ (Submodule.subset_span (by simp)),?_⟩
  rintro rfl
  simp at yw

end
end Tame.Level

end
