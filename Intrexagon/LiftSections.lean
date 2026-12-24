module

public import Intrexagon.MadeLift
public import Intrexagon.CylinderTip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def onPlanes (h : Z ≃ₜ Z) : Strip ≃ₜ Strip := (Homeomorph.refl ℝ).prodCongr h

theorem onPlanes_approx {h : Z ≃ₜ Z} (w : PL.Made h) : PL.Made (onPlanes h) :=
  w.carry

def shrink (u : Z) (s : ℝ) (v : Z) := s • (v-u) + u

theorem shrink_one (u v : Z) : shrink u 1 v = v := by
  rw [shrink,one_smul,sub_add_cancel]

theorem shrink_inv (u : Z) (v : Z) {s : ℝ} (n : s ≠ 0) :
    shrink u s⁻¹ (shrink u s v) = v := by
  simp only [shrink,add_sub_cancel_right,inv_smul_smul₀ n,sub_add_cancel]

theorem shrink_other (u : Z) (v : Z) {s : ℝ} (n : s ≠ 0) :
    shrink u s (shrink u s⁻¹ v) = v := by
  simpa only [inv_inv] using shrink_inv u v (inv_ne_zero n)

theorem shrink_dist (u v w : Z) (s : ℝ) :
    dist (shrink u s v) (shrink u s w) = |s| * dist v w := by
  simp only [shrink,dist_add_right,dist_smul₀,dist_sub_right,Real.norm_eq_abs]

theorem shrink_rad (u v : Z) (s : ℝ) : dist (shrink u s v) u = |s| * dist v u := by
  simpa only [show shrink u s u = u by simp [shrink]] using shrink_dist u v u s

theorem shrink_approx (u : Z) {s : ℝ → ℝ} (pos : ∀ t, 0 < s t) (c : Continuous s) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ ∀ x, H x = (x.1,shrink u (s x.1) x.2) := by
  obtain ⟨H,w,g⟩ := sections s (fun t => u - s t • u) c
    (continuous_const.sub (c.smul continuous_const)) pos
  refine ⟨H,w,fun x => ?_⟩
  rw [g,shrink,smul_sub]
  congr 1
  abel

end
end Tame.Tip

end
