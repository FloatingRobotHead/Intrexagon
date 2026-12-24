module

public import Intrexagon.InteriorMeeting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def weight (V C X : Pt) (u : ℝ) (D : Pt) := u * det V (D-C) / det V (X-C)
def foot (C X D : Pt) (u w : ℝ) := C + (1-w)⁻¹ • (u • (D-C) - w • (X-C))
def interceptAt (V C X : Pt) (u : ℝ) (D : Pt) :=
  foot C X D u (weight V C X u D)

variable {V X C D : Pt} {b c d u w : ℝ}

theorem foot_meets (C X D : Pt) (u : ℝ) (h : w < 1) :
    Meet (foot C X D u w) X C D w u := by
  unfold Meet foot
  rw [add_sub_cancel_left,smul_inv_smul₀ (sub_pos.mpr h).ne',sub_add_cancel]

theorem foot_on (V C X D : Pt) (u : ℝ) (nz : det V (X-C) ≠ 0) :
    det V (interceptAt V C X u D - C) = 0 := by
  unfold interceptAt foot
  rw [add_sub_cancel_left,det_right_form,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,← det_right_form,← det_right_form,weight,div_mul_cancel₀ _ nz,
    sub_self,mul_zero]

theorem weight_zero (V C X : Pt) (u : ℝ) : weight V C X u C = 0 := by simp [weight,det]

theorem intercept_zero (V C X : Pt) (u : ℝ) : interceptAt V C X u C = C := by
  simp [interceptAt,weight_zero,foot]

theorem weight_continuous (V C X : Pt) (u : ℝ) : Continuous (weight V C X u) := by
  unfold weight det
  fun_prop

theorem intercept_ct (V C X : Pt) (u : ℝ) : ContinuousAt (interceptAt V C X u) C := by
  have q : 1 - weight V C X u C ≠ 0 := by simp [weight_zero]
  have a := weight_continuous V C X u
  unfold interceptAt foot
  fun_prop (disch := exact q)

theorem weight_pos (u0 : 0 < u) (hx : 0 < det V (X-C)) (hd : 0 < det V (D-C)) :
    0 < weight V C X u D := div_pos (mul_pos u0 hd) hx

theorem choose_safe (c : ℝ) (e : d < b) : ∃ u, safe c d b u := by
  have k : Continuous (fun s => s*d+(1-s)*c) := by fun_prop
  have n : ∀ᶠ s in 𝓝 (1:ℝ), s*d+(1-s)*c < b :=
    (k.tendsto _).eventually (gt_mem_nhds (by simpa using e))
  obtain ⟨u,lt,h,v⟩ := (Level.straddle_of_nhds (inter_mem (Ioi_mem_nhds zero_lt_one) n)).1
  exact ⟨u,h,lt,v⟩

end
end Tame.Section

end
