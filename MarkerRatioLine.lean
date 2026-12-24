module

public import MarkerRatioLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Realization
noncomputable section

variable {B : ℝ}

private theorem span_undo_full {E F G M : Space} {X H : Space →ₗ[ℝ] ℝ} {a r d : ℝ} {n : Space}
    (hn : H n = 0) (he : H E=d) (hf : H F=d) (hg : H G=d) (hm : H M≠d)
    (base : Submodule.span ℝ {M-Realization.scale X a n r E,
      Realization.scale X a n r F - Realization.scale X a n r E,
      Realization.scale X a n r G - Realization.scale X a n r E} = ⊤)
    (pr : r ≠ 0) (xn : X n=1) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let A := Realization.dilation X a n xn r pr
  have height (x : Space) : H (A x) = H x := by
    change H (x + ((r-1)*(X x-a)) • n) = H x
    rw [map_add,map_smul,hn,smul_zero,add_zero]
  have full : Submodule.span ℝ {A M-A E,A F-A E,A G-A E} = ⊤ :=
    frame_of_height (E := A E) (F := A F) (G := A G) (n := M-A E) base
      ((height E).trans he) ((height F).trans hf) ((height G).trans hg) (by rw [height]; exact hm)
  have sub (x : Space) : A.linear (x-E) = A x - A E := A.toAffineMap.linear_apply_vsub x E
  apply (Submodule.map_eq_top_iff (e := A.linear)).mp
  rw [Submodule.map_span]
  simpa only [Set.image_insert_eq, Set.image_singleton, LinearEquiv.coe_coe,sub] using full

theorem NarrowAt.undo {P : Fin 5 → Space} {M : Space} {H X : Space →ₗ[ℝ] ℝ}
    {d a r : ℝ} {n : Space}
    (h : (∀ i, H (scale X a n r⁻¹ (P i)) = d) → NarrowAt (fun i => scale X a n r⁻¹ (P i)) M B)
    (plane : ∀ i, H (P i) = d) (off : H M ≠ d) (hn : H n = 0)
    (xn : X n = 1) (pr : r ≠ 0) : NarrowAt P M B := by
  obtain ⟨mk,sp⟩ := h fun i => by
    change H (P i + ((r⁻¹-1)*(X (P i)-a)) • n) = d
    simp [hn,plane]
  refine ⟨?_,span_undo_full hn (plane 0) (plane 2) (plane 3) off sp (inv_ne_zero pr) xn⟩
  let A := dilation X a n xn r⁻¹ (inv_ne_zero pr)
  have undo (x : Space) : A.symm.toAffineMap (scale X a n r⁻¹ x) = x := A.symm_apply_apply _
  simpa only [undo] using mk.affine A.symm.toAffineMap

end
end Tame.Triangle

end
