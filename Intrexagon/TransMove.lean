module

public import Intrexagon.TransCross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

theorem inverse_both {E : R3 ≃ₜ R3} (h : Form univ E) : PL.Both E := by
  have t := Poly.inverse h E.continuous.continuousOn E.injective.injOn (by simp)
  have u := inverse_map (k := E.symm) t (fun i _ => E.symm_apply_apply i)
  rw [image_univ,E.surjective.range_eq] at u
  exact ⟨fun D _ => h.mono (subset_univ D),fun D _ => u.mono (subset_univ D)⟩

theorem move {f : R3 → ℝ} (p : Form univ f)
    (l : ∀ x y, |f x - f y| ≤ dist x y) {r : ℝ} (t : 0 < r) (a : ∀ x, f x ∈ Icc 0 r)
    (v : R3) (b : ‖v‖ < r) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ ∀ x, E x = x + (f x / r) • v := by
  obtain ⟨E,_,u⟩ := PL.move_along l t a v b
  refine ⟨E,inverse_both ?_,u⟩
  have s : Form univ (fun x => f x / r) :=
    (p.mul r⁻¹).congr (fun x _ => by rw [div_eq_mul_inv,mul_comm])
  exact ((Writes.ident univ id).add (s.act v)).congr fun x _ => (u x).symm

end
end Tame.Transverse

end
