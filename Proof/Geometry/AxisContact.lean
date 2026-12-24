module

public import CutLimit
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology

def AxisContact (H : ℝ → Space) (L X : Space →ₗ[ℝ] ℝ) (P : Space) (w g Y : ℝ) : Prop :=
  (0:ℝ) ∈ uIoo (X (H w-P)) (X (H g-P)) ∧
    ∀ f ∈ uIcc w g, X (H f-P) = 0 → L (H f-P) < Y

namespace AxisContact
variable {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
  {w g Y T : ℝ} {ι : Type*} {F : Filter ι} {t r : ι → ℝ}

private theorem at_axis (h : AxisContact H L X P w g Y) (lt : Y < T) :
    T*(0-0*Y) ∈ uIoo (cutForm L X Y 0 T 0 (H w-P)) (cutForm L X Y 0 T 0 (H g-P)) ∧
    ∀ f ∈ uIcc w g, cutForm L X Y 0 T 0 (H f-P) = T*(0-0*Y) → L (H f-P) < Y := by
  have ht := sub_pos.mpr lt
  simp only [cutForm_apply,zero_mul,sub_zero,mul_zero]
  constructor
  · have b := h.1
    rw [uIoo_eq_union] at b
    rcases b with ⟨l,u⟩ | ⟨l,u⟩
    · exact mem_uIoo_of_lt (mul_neg_of_pos_of_neg ht l) (mul_pos ht u)
    exact mem_uIoo_of_gt (mul_neg_of_pos_of_neg ht l) (mul_pos ht u)
  exact fun f hf e => h.2 f hf ((mul_eq_zero.mp e).resolve_left ht.ne')

theorem cuts (h : AxisContact H L X P w g Y) (cH : Continuous H)
    {u : ℝ} {y z : ℝ → ℝ} (cy : Tendsto y (𝓝 u) (𝓝 Y)) (cz : Tendsto z (𝓝 u) (𝓝 0))
    (ct : Tendsto t F (𝓝 T)) (cr : Tendsto r F (𝓝 0)) (lt : Y < T) :
    ∀ᶠ a in 𝓝 u, ∀ᶠ n in F, ∃ f ∈ uIcc w g,
      cutForm L X (y a) (z a) (t n) (r n) (H f-P) = t n*(z a-r n*y a) ∧ L (H f-P) < y a :=
  (cut_limit (F := 𝓝 u ×ˢ F) cH (cy.comp tendsto_fst) (cz.comp tendsto_fst)
    (ct.comp tendsto_snd) (cr.comp tendsto_snd) (h.at_axis lt).1 (h.at_axis lt).2).curry

theorem deviation (h : AxisContact H L X P w g 0) (cH : Continuous H)
    (ht : 0 < T) (ℓ x : ℝ) (ct : Tendsto t F (𝓝 T)) (cr : Tendsto r F (𝓝 0)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo (0:ℝ) 1 ∧ ∀ᶠ n in F, ∃ f ∈ uIcc w g,
        cutForm L X (u*ℓ) (u*x) (t n) (r n) (H f-P) =
          t n*(u*x-r n*(u*ℓ)) ∧ L (H f-P) < u*ℓ := by
  have mul (a : ℝ) : Tendsto (fun u : ℝ => u*a) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const a
  exact Eventually.and (Ioo_mem_nhdsGT one_pos)
    ((h.cuts cH (mul ℓ) (mul x) ct cr ht).filter_mono nhdsWithin_le_nhds)

end AxisContact
end Tame.Triangle

end
