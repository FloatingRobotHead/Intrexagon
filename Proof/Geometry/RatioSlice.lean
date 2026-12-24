module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology Set

theorem ratio_slice {y v t q r : ℝ} (hy : 0 < y) (hyv : y < v) (hvt : v < t)
    (hr : 0 < r) (lo : t * (v-y) / (v * (t-y)) < q/r) (hi : q/r < 1) :
    (q-r) * v ∈ uIoo 0 ((0 - r*y) * (t-v) / (t-y)) := by
  have hv := hy.trans hyv
  have hty := sub_pos.mpr (hyv.trans hvt)
  have cross := (div_lt_div_iff₀ (mul_pos hv hty) hr).mp lo
  have diff : q < r := by simpa only [one_mul] using (div_lt_iff₀ hr).mp hi
  have edge : (0 - r*y) * (t-v) / (t-y) < (q-r) * v := by
    apply (div_lt_iff₀ hty).mpr
    linarith only [cross]
  exact mem_uIoo_of_gt edge (mul_neg_of_neg_of_pos (sub_neg.mpr diff) hv)

theorem ratio_slice_eventually {V T d : ℝ} {v t q r : ℕ → ℝ}
    (hV : 0 < V) (hVT : V < T) (hd : 0 < d)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (rat : ∀ n, 0 < r n ∧ q n / r n ∈ Ioo d 1) :
    ∀ᶠ y in 𝓝[<] V, y ∈ Ioo (0:ℝ) V ∧
      ∀ᶠ n in atTop, y < v n ∧ v n < t n ∧
        (q n - r n) * v n ∈ uIoo 0 ((0 - r n * y) * (t n - v n) / (t n - y)) := by
  have snd : Tendsto Prod.snd (𝓝 V ×ˢ (atTop : Filter ℕ)) atTop := tendsto_snd
  have a := cv.comp snd
  have b := ct.comp snd
  have y : Tendsto Prod.fst (𝓝 V ×ˢ (atTop : Filter ℕ)) (𝓝 V) := tendsto_fst
  have limit := (b.mul (a.sub y)).div (a.mul (b.sub y)) (mul_pos hV (sub_pos.mpr hVT)).ne'
  simp only [sub_self,mul_zero,zero_div] at limit
  have small := (limit.eventually_lt_const hd).curry
  filter_upwards [Ioo_mem_nhdsLT hV,small.filter_mono nhdsWithin_le_nhds] with y hy below
  refine ⟨hy,?_⟩
  filter_upwards [cv.eventually_const_lt hy.2,cv.eventually_lt ct hVT,below] with n hyv hvt cut
  exact ⟨hyv,hvt,ratio_slice hy.1 hyv hvt (rat n).1 (cut.trans (rat n).2.1) (rat n).2.2⟩

end Tame.Triangle

end
