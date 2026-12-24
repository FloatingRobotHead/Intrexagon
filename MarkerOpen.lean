module

public import Tame.TriangleTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology

private theorem coeff_on_plane {E M F G X : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (sp : Submodule.span ℝ {M-E,F-E,G-E} = ⊤) (hm : H M ≠ s)
    (he : H E = s) (hf : H F = s) (hg : H G = s) (hx : H X = s) :
    (coeff E M F G X).1 = 0 := by
  have val := value_of_point (A := E) (U := M) (W := F) (Z := G)
    H s (coeff_normal E M F G X)
  rw [point_coeff sp,he,hf,hg,hx,sub_self,mul_zero,mul_zero,mul_zero,
    add_zero,add_zero,sub_zero] at val
  exact neg_eq_zero.mp ((mul_eq_zero.mp val.symm).resolve_right (sub_ne_zero.mpr hm))

def NarrowAt (P : Fin 5 → Space) (M : Space) (B : ℝ) : Prop :=
  Narrow (P 0) (P 1) (P 2) (P 3) (P 4) B ∧ Submodule.span ℝ {M-P 0,P 2-P 0,P 3-P 0} = ⊤

variable {B : ℝ}

theorem NarrowAt.open_in_plane {P : Fin 5 → Space} {M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : NarrowAt P M B) (off : H M ≠ d) :
    ∀ᶠ Q in 𝓝 P, (∀ i, H (Q i)=d) → NarrowAt Q M B := by
  obtain ⟨⟨mk,bound⟩,sp⟩ := h
  let valid := {p : Coeff × Coeff | markerCore p.1 p.2 ∧
    p.1.2.1*p.2.2.2.1-p.1.2.2.1*p.2.2.1 < B*p.2.2.1}
  have op : IsOpen valid := by
    simp only [valid,Set.ofPred_and]
    exact core_open.inter (isOpen_lt (by fun_prop) (by fun_prop))
  have init : (coeff (P 0) M (P 2) (P 3) (P 1),coeff (P 0) M (P 2) (P 3) (P 4)) ∈ valid := by
    obtain ⟨eqv,eqd⟩ := mk.nominal sp
    rw [eqv,eqd]
    exact ⟨mk.core,bound⟩
  have c (i : Fin 5) := (continuous_apply i).tendsto P
  filter_upwards [eventually_rows sp (c 0) tendsto_const_nhds (c 1) (c 2) (c 3) (c 4)
    (op.eventually_mem init)] with Q hp plane
  obtain ⟨sp',core,small⟩ := hp
  have in_plane (i) := coeff_on_plane sp' off (plane 0) (plane 2) (plane 3) (plane i)
  exact ⟨⟨⟨_,_,core,coeff_normal _ _ _ _ _,coeff_normal _ _ _ _ _,in_plane 1,in_plane 4,
    (point_base (in_plane 1) M).trans (point_coeff sp'),
    (point_base (in_plane 4) M).trans (point_coeff sp')⟩,small⟩,sp'⟩

end Tame.Triangle

end
