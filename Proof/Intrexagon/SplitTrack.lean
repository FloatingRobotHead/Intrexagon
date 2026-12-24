module

public import Intrexagon.Twice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Matrix Minor Placed
noncomputable section

def Switch (g : ℝ → ℝ) (t σ : ℝ) : Prop :=
  Oscillates g t ∨ ((∀ a < t, ∃ x ∈ Ioo a t, 0 < σ * g x) ∧
    (∀ b > t, ∃ x ∈ Ioo t b, σ * g x < 0))

variable {g : ℝ → ℝ} {t σ v w : ℝ}

theorem Switch.twice (h : Switch g t σ) (zero : g t = 0) (cg : Continuous g)
    (a : 0 < σ*v) (b : σ*w < 0) : Twice g t v w := by
  rcases h with o|⟨l,r⟩
  · exact o.twice cg v w
  intro ε pos
  have left := sub_lt_self t pos
  have right := lt_add_of_pos_right t pos
  obtain ⟨x,⟨lx,xt⟩,p⟩ := l _ left
  obtain ⟨y,⟨ty,ry⟩,n⟩ := r _ right
  filter_upwards [signed_hit isPreconnected_Ioc (right_mem_Ioc.mpr left) zero cg
    ⟨lx,xt.le⟩ p a scale_small scale_pos,
    signed_hit isPreconnected_Ico (left_mem_Ico.mpr right) zero cg ⟨ty.le,ry⟩
      (show 0 < -σ*g y by simpa using n) (show 0 < -σ*w by simpa using b)
      scale_small scale_pos] with k ⟨u,hu,ne,e⟩ ⟨q,hq,_,e'⟩
  refine ⟨u,q,?_,?_,(hu.2.lt_of_ne ne).trans_le hq.1,e,e'⟩
  · rw [← Metric.mem_ball,Real.ball_eq_Ioo]
    exact ⟨hu.1,hu.2.trans_lt right⟩
  · rw [← Metric.mem_ball,Real.ball_eq_Ioo]
    exact ⟨left.trans_le hq.1,hq.2⟩

theorem shift_mark (b a x z y : ℝ) :
    baseline a b 0 0 (mark x z y) = mark x (z-interp x a b) y := by
  rw [baseline_mark,show interp x 0 0 = 0 by simp [interp],sub_zero]

def frameAt (J : Camera) (b a : ℝ) (k : ℕ → ℕ) (i : ℕ) : Hom :=
  (baseline a b 0 0).comp (J.stretch (k i))

namespace Track
variable {J : Camera} {K : Knot} {p x z b a dx dz : ℝ} {k : ℕ → ℕ}

def viewer (K : Knot) (p : ℝ) (J : Camera) (b a : ℝ) (k : ℕ → ℕ) :
    Track K p (frameAt J b a k) p eye :=
  origin K p (fun i => (congrArg (baseline a b 0 0) (J.view (k i))).trans (baseline_infty a b 0 0 1 0))

theorem relative (h : AtPlane J K p t x z) (can : Can (signal J K p) t v)
    (hk : Tendsto k atTop atTop) (ex : x = dx) (ez : z-interp dx a b = dz) :
    Nonempty (Track K p (frameAt J b a k) t (mark dx dz v)) := by
  obtain ⟨T⟩ := (h.reach can).reindex hk
  rw [← ez,← ex,← shift_mark]
  exact ⟨T.map (baseline a b 0 0)⟩

theorem double (h : AtPlane J K p t x z) (two : Switch (signal J K p) t σ)
    (av : 0 < σ*v) (bw : σ*w < 0) (ez : z-interp x a b = dz) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∃ A : Track K p (frameAt J b a k) t (mark x dz v),
      ∃ B : Track K p (frameAt J b a k) t (mark x dz w), A.Earlier B := by
  have av' : 0 < σ*(z⁻¹*v) := by
    rw [mul_left_comm]
    exact mul_pos (inv_pos.mpr h.height) av
  have bw' : σ*(z⁻¹*w) < 0 := by
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr h.height) bw
  obtain ⟨m,hm,A,B,ab⟩ := h.pair (two.twice h.level (continuous_signal J K p) av' bw')
  refine ⟨m,hm,?_⟩
  rw [← ez,← shift_mark,← shift_mark]
  exact ⟨A.map (baseline a b 0 0),B.map (baseline a b 0 0),ab⟩

end Track
end
end Tame.Level

end
