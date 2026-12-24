module

public import Intrexagon.Camera

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
open Set Filter Topology Metric
noncomputable section

def Brackets (g : ℝ → ℝ) (S : Set ℝ) :=
  (∃ i ∈ S, g i < 0) ∧ (∃ j ∈ S, 0 < g j)

def Oscillates (g : ℝ → ℝ) (t : ℝ) :=
  (∀ r < t, Brackets g (Ioo r t)) ∨ (∀ r > t, Brackets g (Ioo t r))

def Twice (g : ℝ → ℝ) (t v w : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ u y : ℝ,
    dist u t < ε ∧ dist y t < ε ∧ u < y ∧ g u = scale k * v ∧ g y = scale k * w

variable {g : ℝ → ℝ} {t r s v w a b c : ℝ}

theorem Brackets.values (h : Brackets g (Ioo r s)) (cg : Continuous g) (v : ℝ) :
    ∀ᶠ k in atTop, ∃ u ∈ Ioo r s, g u = scale k * v := by
  obtain ⟨⟨i,ir,gi⟩,⟨j,jr,gj⟩⟩ := h
  have ht : Tendsto (fun k => scale k * v) atTop (𝓝 0) := by
    simpa only [zero_mul] using scale_small.mul_const v
  filter_upwards [ht.eventually (Icc_mem_nhds gi gj)] with k hk
  exact isPreconnected_Ioo.intermediate_value ir jr cg.continuousOn hk

theorem Oscillates.windows (h : Oscillates g t) {ε : ℝ} (e : 0 < ε) :
    ∃ a b c : ℝ, t-ε ≤ a ∧ c ≤ t+ε ∧ Brackets g (Ioo a b) ∧ Brackets g (Ioo b c) := by
  rcases h with l|r
  · obtain ⟨⟨i,im,ni⟩,⟨j,jm,pj⟩⟩ := l (t-ε) (sub_lt_self _ e)
    obtain ⟨b,hb,bt⟩ := exists_between (max_lt im.2 jm.2)
    exact ⟨t-ε,b,t,le_rfl,(lt_add_of_pos_right _ e).le,
      ⟨⟨i,⟨im.1,(le_max_left _ _).trans_lt hb⟩,ni⟩,
       ⟨j,⟨jm.1,(le_max_right _ _).trans_lt hb⟩,pj⟩⟩,l b bt⟩
  · obtain ⟨⟨i,im,ni⟩,⟨j,jm,pj⟩⟩ := r (t+ε) (lt_add_of_pos_right _ e)
    obtain ⟨b,tb,bh⟩ := exists_between (lt_min im.1 jm.1)
    exact ⟨t,b,t+ε,(sub_lt_self _ e).le,le_rfl,r b tb,
      ⟨i,⟨bh.trans_le (min_le_left _ _),im.2⟩,ni⟩,
      ⟨j,⟨bh.trans_le (min_le_right _ _),jm.2⟩,pj⟩⟩

theorem Oscillates.twice (h : Oscillates g t) (cg : Continuous g) (v w : ℝ) : Twice g t v w := by
  intro ε e
  obtain ⟨a,b,c,ha,hc,l,r⟩ := h.windows e
  filter_upwards [l.values cg v,r.values cg w] with k hl hr
  obtain ⟨u,⟨au,ub⟩,gu⟩ := hl
  obtain ⟨y,⟨by',yc⟩,gy⟩ := hr
  have left := ha.trans_lt au
  have right := yc.trans_le hc
  have uy := ub.trans by'
  refine ⟨u,y,?_,?_,uy,gu,gy⟩
  · rw [← mem_ball,Real.ball_eq_Ioo]
    exact ⟨left,uy.trans right⟩
  · rw [← mem_ball,Real.ball_eq_Ioo]
    exact ⟨left.trans uy,right⟩

theorem left_oscillation (hr : t < r) (flat : ∀ i ∈ Icc t r, g i = 0)
    (pg : Plus g t) (ng : Minus g t) : Oscillates g t := by
  left
  intro a at'
  obtain ⟨i,⟨ai,ir⟩,ni⟩ := frequently_iff.mp ng (Ioo_mem_nhds at' hr)
  obtain ⟨j,⟨aj,jr⟩,pj⟩ := frequently_iff.mp pg (Ioo_mem_nhds at' hr)
  exact ⟨⟨i,⟨ai,lt_of_not_ge fun ti => ni.ne (flat i ⟨ti,ir.le⟩)⟩,ni⟩,
    ⟨j,⟨aj,lt_of_not_ge fun tj => pj.ne' (flat j ⟨tj,jr.le⟩)⟩,pj⟩⟩

theorem Twice.sequence (h : Twice g t v w) :
    ∃ (k : ℕ → ℕ) (u y : ℕ → ℝ), Tendsto k atTop atTop ∧ Tendsto u atTop (𝓝 t) ∧
    Tendsto y atTop (𝓝 t) ∧ ∀ i, u i < y i ∧ g (u i) = scale (k i) * v ∧
      g (y i) = scale (k i) * w := by
  have ex (i : ℕ) : ∃ k ≥ i, ∃ u y : ℝ, dist u t < scale i ∧ dist y t < scale i ∧
      u < y ∧ g u = scale k * v ∧ g y = scale k * w := by
    obtain ⟨k,ik,q⟩ := ((eventually_ge_atTop i).and (h _ (scale_pos i))).exists
    exact ⟨k,ik,q⟩
  choose k ik u y p using ex
  exact ⟨k,u,y,tendsto_atTop_mono ik tendsto_id,scale_tendsto (fun i => (p i).1),
    scale_tendsto (fun i => (p i).2.1),fun i => (p i).2.2⟩

theorem AtPlane.pair {J : Camera} {K : Knot} {p x z : ℝ} (h : AtPlane J K p t x z)
    (two : Twice (signal J K p) t (z⁻¹*v) (z⁻¹*w)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Pair K p (J.stretch ∘ k) t t (mark x z v) (mark x z w) := by
  obtain ⟨k,u,y,hk,hu,hy,e⟩ := two.sequence
  exact ⟨k,hk,⟨u,fun _ => z,hu,fun _ => h.height,
      h.limit (k := k) hu (Eventually.of_forall fun i => (e i).2.1)⟩,
    ⟨y,fun _ => z,hy,fun _ => h.height,
      h.limit (k := k) hy (Eventually.of_forall fun i => (e i).2.2)⟩,
    Eventually.of_forall fun i => (e i).1⟩

theorem continuous_signal (J : Camera) (K : Knot) (p : ℝ) : Continuous (signal J K p) :=
  J.Y.continuous.comp (K.continuous.sub continuous_const)

end
end Tame.Placed

end
