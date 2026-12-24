module

public import Intrexagon.Reach
public import Intrexagon.Displace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
open Filter Topology Matrix Minor
noncomputable section

structure Camera where
  L : Space →L[ℝ] ℝ
  X : Space →L[ℝ] ℝ
  Y : Space →L[ℝ] ℝ

def signal (J : Camera) (K : Knot) (p : ℝ) := J.Y ∘ ray K p
def scale (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
theorem scale_pos (i) : 0 < scale i := by unfold scale; positivity
theorem scale_small : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem scale_tendsto {f : ℕ → ℝ} {b : ℝ} (h : ∀ n, dist (f n) b < scale n) :
    Tendsto f atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  exact (scale_small.eventually (gt_mem_nhds pos)).mono fun n hn => (h n).trans hn

def Camera.stretch (J : Camera) (i : ℕ) : Hom :=
  let coord (f : Space →L[ℝ] ℝ) := f.toLinearMap.comp (LinearMap.snd ℝ ℝ Space)
  LinearMap.pi ![coord J.L,coord J.X,LinearMap.fst ℝ ℝ Space,(scale i)⁻¹ • coord J.Y]

theorem Camera.stretch_apply (J : Camera) (i : ℕ) (r : ℝ) (y : Space) :
    J.stretch i (r,y) = ![J.L y,J.X y,r,J.Y y / scale i] := by
  rw [div_eq_inv_mul]
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Camera.view (J : Camera) (i : ℕ) : J.stretch i (1,0) = eye := by
  rw [J.stretch_apply,map_zero,map_zero,map_zero,zero_div]
  rfl

theorem Camera.stretch_limit (J : Camera) {u : ℕ → Space} {w : ℕ → ℝ} {k : ℕ → ℕ}
    {y : Space} {z v : ℝ} (cu : Tendsto u atTop (𝓝 y)) (cw : Tendsto w atTop (𝓝 z))
    (eq : ∀ᶠ i in atTop, w i * J.Y (u i) = scale (k i) * v) :
    Tendsto (fun i => J.stretch (k i) (w i,w i • u i)) atTop
      (𝓝 ![z * J.L y,z * J.X y,z,v]) := by
  simp only [J.stretch_apply,map_smul,smul_eq_mul]
  apply tendsto_pi_nhds.mpr
  have spatial (f : Space →L[ℝ] ℝ) : Tendsto (fun i => w i * f (u i)) atTop (𝓝 (z * f y)) :=
    cw.mul ((f.continuous.tendsto _).comp cu)
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨spatial J.L,spatial J.X,cw,(tendsto_const_nhds (x := v)).congr' ?_⟩
  filter_upwards [eq] with i hi
  exact ((div_eq_iff (scale_pos (k i)).ne').mpr (hi.trans (mul_comm ..))).symm

structure AtPlane (J : Camera) (K : Knot) (p t x z : ℝ) : Prop where
  height : 0 < z
  denom : z * J.L (ray K p t) = 1
  horiz : z * J.X (ray K p t) = x
  level : signal J K p t = 0

variable {J : Camera} {K : Knot} {p t x z v : ℝ}

theorem AtPlane.limit (h : AtPlane J K p t x z) {u : ℕ → ℝ} {k : ℕ → ℕ}
    (cu : Tendsto u atTop (𝓝 t))
    (eq : ∀ᶠ i in atTop, signal J K p (u i) = scale (k i) * (z⁻¹ * v)) :
    Tendsto (fun i => J.stretch (k i) (z,z • ray K p (u i))) atTop (𝓝 (mark x z v)) := by
  have cr : Continuous (ray K p) := K.continuous.sub continuous_const
  unfold mark
  rw [← h.denom,← h.horiz]
  apply J.stretch_limit ((cr.tendsto t).comp cu) tendsto_const_nhds
  filter_upwards [eq] with i hi
  change z * signal J K p (u i) = _
  rw [hi,mul_left_comm,mul_inv_cancel_left₀ h.height.ne']

theorem AtPlane.reach (h : AtPlane J K p t x z) (can : Can (signal J K p) t v) :
    Reach K p J.stretch t (mark x z v) := by
  have cr : Continuous (ray K p) := K.continuous.sub continuous_const
  obtain ⟨u,cu,eq⟩ := (can.mul_pos (inv_pos.mpr h.height)).approach h.level
    (J.Y.continuous.comp cr) scale_small scale_pos
  exact ⟨u,fun _ => z,cu,fun _ => h.height,h.limit (k := id) cu eq⟩

theorem reach_off (pos : 0 < signal J K p t) : Reach K p J.stretch t off := by
  change 0 < J.Y (ray K p t) at pos
  let w (i : ℕ) := scale i / J.Y (ray K p t)
  have small : Tendsto w atTop (𝓝 0) := by
    simpa [w] using scale_small.div_const (J.Y (ray K p t))
  refine ⟨fun _ => t,w,tendsto_const_nhds,fun i => div_pos (scale_pos i) pos,?_⟩
  have eq (i : ℕ) : w i * J.Y (ray K p t) = scale i * 1 := by
    rw [mul_one,div_mul_cancel₀ _ pos.ne']
  simpa only [zero_mul,off,id_eq] using J.stretch_limit (k := id)
    (tendsto_const_nhds (x := ray K p t)) small (Eventually.of_forall eq)

end
end Tame.Placed

end
