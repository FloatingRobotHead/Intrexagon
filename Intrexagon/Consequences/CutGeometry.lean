module

public import Intrexagon.Consequences.Signs
public import Intrexagon.Consequences.Heights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace IndependentIntrexagon.Hull
open Set Triangle
noncomputable section

/-- A single pair of points works for all planes meeting the closed segment. -/
def Witness (v : Six) (P Q : Space) : Prop :=
  P ≠ Q ∧ ∀ (H : Space →ₗ[ℝ] ℝ) (s : ℝ), H ≠ 0 →
    (H P-s)*(H Q-s) ≤ 0 → Good (fun i => H (v i)-s)

private theorem nonflat {v : Six}
    (sp : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤)
    {H : Space →ₗ[ℝ] ℝ} (ne : H ≠ 0) (s : ℝ)
    (flat : ∀ i, H (v i)-s = 0) : False := by
  have eq (i) := sub_eq_zero.mp (flat i)
  have sub : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} ≤ LinearMap.ker H := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> simp [LinearMap.mem_ker,eq]
  rw [sp] at sub
  exact ne (LinearMap.ext fun x => sub (Submodule.mem_top (x := x)))

def mix (a b : ℝ) (X Y : Space) := (a+b)⁻¹ • (a • X + b • Y)

theorem mix_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X Y : Space) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) :
    a*(H X-s)+b*(H Y-s) = (a+b)*(H (mix a b X Y)-s) := by
  simp only [mix,map_smul,map_add,smul_eq_mul]
  rw [mul_sub (a+b),← mul_assoc,mul_inv_cancel₀ (add_pos ha hb).ne']
  ring

set_option maxHeartbeats 1200000 in
theorem geometric_witness {v : Six} {a u w z b c x y : ℝ}
    (sp : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤)
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) (ht : 0<b*w-a*y)
    (nePQ : mix w z (v 3) (v 4) ≠ mix (b*u-a*c) b (v 1) (v 2)) : ∃ P Q, Witness v P Q := by
  refine ⟨_,_,nePQ,?_⟩
  intro H s ne meet
  let h (i : Fin 6) := H (v i)-s
  let p := w*h 3 + z*h 4
  let q := (b*u-a*c)*h 1 + b*h 2
  have red : h 2 = -u*h 1+z*h 4+w*h 3-a*h 0 := by
    simpa only [ev] using (value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nv)
  have blue : h 5 = -c*h 1+x*h 4+y*h 3-b*h 0 := by
    simpa only [ed] using (value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nd)
  apply signs (h := h) (p := p) (q := q) (mul_pos ha hb) hb (mul_pos ha hc)
    hu hw hz hr (div_pos hw ha) hb zero_lt_one (div_pos ht ha)
  · unfold p q
    linear_combination b*red
  · rfl
  · rfl
  · unfold p q
    field_simp
    linear_combination a*w*blue - b*w*red
  · exact nonflat sp ne s
  · unfold p q h
    rw [mix_val hw hz,mix_val hu hb,mul_mul_mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (add_pos hw hz) (add_pos hu hb)).le meet
end
end IndependentIntrexagon.Hull

end
