module

public import MarkerRatio

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle

private theorem point_affine {r : Coeff} (hn : Normal r)
    (A : Space →ᵃ[ℝ] Space) (E F G : Space) :
    point (A E) (A E) (A F) (A G) r = A (point E E F G r) := by
  have sub (x : Space) : A x - A E = A.linear (x-E) := (A.linear_apply_vsub x E).symm
  have eq := point_sub (A E) (A E) (A F) (A G) hn
  exact sub_left_inj.mp (eq.trans (by
    rw [sub,sub,sub,sub,point_sub _ _ _ _ hn,map_add,map_add,map_smul,map_smul,map_smul]))

theorem Narrow.affine {B : ℝ} {E Q F G T : Space} (h : Narrow E Q F G T B)
    (A : Space →ᵃ[ℝ] Space) :
    Narrow (A E) (A Q) (A F) (A G) (A T) B := by
  obtain ⟨m,bound⟩ := h
  exact ⟨⟨m.v,m.d,m.core,m.nv,m.nd,m.zv,m.zd,
    (point_affine m.nv A E F G).trans (congrArg A m.ev),
    (point_affine m.nd A E F G).trans (congrArg A m.ed)⟩,bound⟩

theorem lift_narrow {B : ℝ} (P : Fin 5 → Space)
    {H L X : Space →ₗ[ℝ] ℝ} {M n : Space} {a d : ℝ} {i j : Fin 5}
    (pen : Narrow (P 0) (P 1) (P 2) (P 3) (P 4) B)
    (plane : ∀ b, H (P b) = d) (line : ∀ b, X (P b) = a)
    (off : H M ≠ d) (hn : H n = 0) (xn : X n = 1) (sep : L (P 2 - P 0) ≠ 0)
    (ne : L (P i) ≠ L (P j)) :
    ∃ h : Fin 5 → ℝ, h i = 0 ∧ h j = 0 ∧ NarrowAt (fun k => P k + h k • n) M B := by
  obtain ⟨mk,bound⟩ := pen
  let heights : Fin 5 → ℝ := ![0, mk.v.2.1, 0, 1, mk.d.2.1]
  let c := (heights i - heights j) / (L (P j) - L (P i))
  let h := fun k => heights k - heights i + c * (L (P k) - L (P i))
  have hi : h i = 0 := by simp [h]
  have hj : h j = 0 := by
    dsimp only [h, c]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
    ring
  refine ⟨h,hi,hj,?_,lateral_span (h := h) plane line off hn xn sep (c := c) ?_ ?_⟩
  case refine_2 => simp [h,heights]; ring
  case refine_3 => simp [h,heights]; ring
  let A : Space →ᵃ[ℝ] Space := (LinearMap.id + c • L.smulRight n).toAffineMap -
    AffineMap.const ℝ Space ((heights i + c * L (P i)) • n)
  have step (k) : P k + h k • n = A (P k) + heights k • n := by
    change _ = P k + c • (L (P k) • n) - (heights i + c * L (P i)) • n + heights k • n
    unfold h
    generalize c = r
    module
  simp only [step]
  have raise (r : Coeff) (hr : Normal r) :
      point (A (P 0)) (A (P 0)) (A (P 2)) (A (P 3) + n) r =
        A (point (P 0) (P 0) (P 2) (P 3) r) + r.2.1 • n := by
    rw [← point_affine hr]
    simp only [point,smul_add]
    abel
  refine ⟨⟨mk.v,mk.d,mk.core,mk.nv,mk.nd,mk.zv,mk.zd,?_,?_⟩,bound⟩
  · simpa [heights,mk.ev] using raise _ mk.nv
  simpa [heights,mk.ed] using raise _ mk.nd

end Tame.Triangle

end
