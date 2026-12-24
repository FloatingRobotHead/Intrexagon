module

public import Tame.Affine
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
open Filter Topology Set Metric
noncomputable section

def Plus (g : ℝ → ℝ) (t : ℝ) := ∃ᶠ u in 𝓝 t, 0 < g u
def Minus (g : ℝ → ℝ) (t : ℝ) := ∃ᶠ u in 𝓝 t, g u < 0

def Can (g : ℝ → ℝ) (t v : ℝ) := (0 < v → Plus g t) ∧ (v < 0 → Minus g t)

variable {g : ℝ → ℝ} {t v : ℝ}

theorem Can.zero (g : ℝ → ℝ) (t : ℝ) : Can g t 0 := by simp [Can]
theorem Plus.can (p : Plus g t) (h : 0 < v) : Can g t v :=
  ⟨fun _ => p,fun e => (not_lt.mpr h.le e).elim⟩
theorem Minus.can (m : Minus g t) (h : v < 0) : Can g t v :=
  ⟨fun e => (not_lt.mpr h.le e).elim,fun _ => m⟩

theorem Can.mul_pos {x : ℝ} (h : Can g t v) (hp : 0 < x) : Can g t (x*v) :=
  ⟨fun e => h.1 ((mul_pos_iff_of_pos_left hp).mp e),
    fun e => h.2 (lt_of_not_ge fun z => (not_lt.mpr (mul_nonneg hp.le z)) e)⟩

theorem signed_hit {S : Set ℝ} (conn : IsPreconnected S) (ht : t ∈ S)
    (g₀ : g t = 0) (cg : Continuous g) {x σ : ℝ} (hx : x ∈ S)
    (p : 0 < σ*g x) (q : 0 < σ*v)
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (pos : ∀ i, 0 < δ i) :
    ∀ᶠ i in atTop, ∃ u ∈ S, u ≠ t ∧ g u = δ i * v := by
  have c : Continuous (fun y => σ*g y) := continuous_const.mul cg
  have lim : Tendsto (fun i => σ*(δ i*v)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (small.mul_const v).const_mul σ
  filter_upwards [lim.eventually (gt_mem_nhds p)] with i hi
  have lo : σ*g t < σ*(δ i*v) := by
    rw [g₀,mul_zero,mul_left_comm]
    exact mul_pos (pos i) q
  obtain ⟨u,hu,e⟩ := conn.intermediate_value ht hx c.continuousOn ⟨lo.le,hi.le⟩
  exact ⟨u,hu,fun h => lo.ne (h ▸ e),mul_left_cancel₀ (left_ne_zero_of_mul p.ne') e⟩

private theorem inside (g₀ : g t = 0) (cg : Continuous g) (h : Can g t v)
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (pos : ∀ i, 0 < δ i)
    {V : Set ℝ} (hv : V ∈ 𝓝 t) :
    ∀ᶠ i in atTop, δ i * v ∈ g '' V := by
  obtain ⟨a,b,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  have win := Ioo_mem_nhds ht.1 ht.2
  by_cases z : v = 0
  · exact Eventually.of_forall fun i => ⟨t,sub ht,by rw [z,mul_zero,g₀]⟩
  have witness : ∃ u ∈ Ioo a b, 0 < v*g u := by
    rcases lt_or_gt_of_ne z with neg|pos'
    · obtain ⟨u,m,s⟩ := frequently_iff.mp (h.2 neg) win
      exact ⟨u,m,mul_pos_of_neg_of_neg neg s⟩
    obtain ⟨u,m,s⟩ := frequently_iff.mp (h.1 pos') win
    exact ⟨u,m,mul_pos pos' s⟩
  obtain ⟨u,m,w⟩ := witness
  filter_upwards [signed_hit isPreconnected_Ioo ht g₀ cg m w (mul_self_pos.mpr z) small pos]
    with i ⟨y,my,_,e⟩
  exact ⟨y,sub my,e⟩

theorem Can.approach (h : Can g t v) (g₀ : g t = 0) (cg : Continuous g)
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (pos : ∀ i, 0 < δ i) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧ ∀ᶠ i in atTop, g (u i) = δ i * v := by
  let M (i) := g ⁻¹' ({δ i * v} : Set ℝ)
  have ex (i) : ∃ a : ℝ, (M i).Nonempty →
      a ∈ M i ∧ infDist t (M i) = dist t a := by
    by_cases ne : (M i).Nonempty
    · obtain ⟨a,ha,e⟩ := (isClosed_singleton.preimage cg).exists_infDist_eq_dist ne t
      exact ⟨a,fun _ => ⟨ha,e⟩⟩
    exact ⟨t,fun hn => (ne hn).elim⟩
  choose u best using ex
  refine ⟨u,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε e
    filter_upwards [inside g₀ cg h small pos (ball_mem_nhds t e)] with i hi
    obtain ⟨a,ha,eq⟩ := hi
    have m : a ∈ M i := eq
    rw [dist_comm,← (best i ⟨a,m⟩).2]
    exact (infDist_le_dist_of_mem m).trans_lt (by simpa [mem_ball,dist_comm] using ha)
  · filter_upwards [inside g₀ cg h small pos univ_mem] with i hi
    obtain ⟨a,_,eq⟩ := hi
    exact (best i ⟨a,eq⟩).1

end
end Tame.Placed

end
