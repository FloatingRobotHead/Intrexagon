module

public import SquarePL

@[expose] public section
namespace WeakSakuma
open Set Metric Tame.Poly

theorem squareRead_form (S : Set (ℝ × ℝ)) : Form S squareRead := by
  have w := Writes.ident S id
  have u := (w.fst.add w.snd).mul (2:ℝ)⁻¹
  have l := ((Writes.const S id (1:ℝ)).sub u).mul (4:ℝ)⁻¹
  have r := ((Writes.const S id (3:ℝ)).add u).mul (4:ℝ)⁻¹
  refine l.either r ?_
  intro x _
  simp only [squareRead,id_eq,inv_mul_eq_div]
  split <;> simp

theorem squareRead_rim {p : ℝ × ℝ} (hp : ‖p‖ = 1) :
    rim (modOne (squareRead p)) = p := by
  obtain ⟨h,e⟩ := squareRead_right hp
  exact (square_apply h).trans e

end WeakSakuma
end
