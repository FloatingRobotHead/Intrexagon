module

public import OpenPairsResolved
public import IntervalSquares

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Filter Topology Lift
noncomputable section

def signedCols (p B D : ℝ) (v y : Model.Point) : Displacement.Columns :=
  fun i => Model.orient i • Model.changed p B D v y i

theorem signedCols_independent {p B D : ℝ} {v y : Model.Point}
    (sec : Model.Sectors (Model.changed p B D v y)) :
    Displacement.Independent (signedCols p B D v y) := by
  intro i j ne
  change area (Model.orient i • Model.changed p B D v y i)
    (Model.orient j • Model.changed p B D v y j) ≠ 0
  rw [area_scaled]
  exact mul_ne_zero (mul_ne_zero (Model.orient_ne _) (Model.orient_ne _)) (sec.ordered.area_ne ne)

theorem signedCols_tendsto (p : ℝ) {α : Type*} {l : Filter α}
    {B D : α → ℝ} {v y : α → Model.Point} {B₀ D₀ : ℝ} {v₀ y₀ : Model.Point}
    (hb : Tendsto B l (𝓝 B₀)) (hd : Tendsto D l (𝓝 D₀))
    (hv : Tendsto v l (𝓝 v₀)) (hy : Tendsto y l (𝓝 y₀))
    (b0 : B₀ ≠ 0) (d0 : D₀ ≠ 0) (i : Fin 6) :
    Tendsto (fun a => signedCols p (B a) (D a) (v a) (y a) i) l
      (𝓝 (signedCols p B₀ D₀ v₀ y₀ i)) := by
  exact tendsto_const_nhds.smul (Model.changed_tendsto p hb hd hv hy b0 d0 i)

theorem signedCols_mix (P : Fin 6 → Space) (H : Space →ₗ[ℝ] ℝ) (d p : ℝ)
    (B D δ : ℝ) (v y : Model.Point) :
    Displacement.mix (signedCols p B D v y)
      (fun i => (H (P (modelToCyclic i)) - d) / δ) =
    ((H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace v)) - H (P 2)) / (B * δ),
     (H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace y)) - H (P 5)) / (D * δ)) := by
  let h : Fin 6 → ℝ := fun i => (H (P (modelToCyclic i)) - d) / δ
  obtain ⟨r,s⟩ := Model.row_equations p B D v y h
  rw [Model.row_sum] at r s
  change (∑ i, h i * (Model.orient i * (Model.changed p B D v y i).1),
          ∑ i, h i * (Model.orient i * (Model.changed p B D v y i).2)) = _
  rw [r,s]
  have eval (q : Model.Point) : Model.frame p h q =
      (H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace q)) - d) / δ := by
    let g := (δ⁻¹ : ℝ) • (H.toAffineMap - AffineMap.const ℝ Space d)
    simp only [Model.frame,h,div_eq_inv_mul _ δ]
    exact frame_functional g (P 0) (P 1) (P 3) (P 4) p q
  simp only [eval,h,← sub_div,sub_sub_sub_cancel_right,← div_mul_eq_div_div]
  rw [mul_comm δ B,mul_comm δ D]
  rfl

end
end Tame.Ray.Box

end
