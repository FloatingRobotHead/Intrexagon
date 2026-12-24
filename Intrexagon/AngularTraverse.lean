module

public import Intrexagon.AngularRatio

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {I F : Set ℝ}
variable {m σ : ℝ} {q : ℝ} {g : ℝ → ℝ}

theorem horizontal_intermediate (c : IsPreconnected I)
    {f : ℝ → ℝ} (u : ContinuousOn f I)
    (s : f '' I ∈ 𝓝 d) (m : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (d,d), ∀ F : ℝ → ℝ, ContinuousOn F I →
      (∀ i ∈ I, |F i| < m) → ∃ i ∈ I, f i = w.1 + F i*(w.2-w.1) := by
  obtain ⟨⟨_,xd,i,mi,rfl⟩,_,dy,j,mj,rfl⟩ := Level.straddle_of_nhds s
  have p := continuous_fst.tendsto (d,d)
  have z := ((continuous_snd.tendsto (d,d)).sub p).abs.const_mul m
  have z' : Tendsto (fun w : ℝ × ℝ => m * |w.2-w.1|) (𝓝 (d,d)) (𝓝 0) := by simpa using z
  filter_upwards [(p.sub z').eventually (lt_mem_nhds (by simpa using xd)),
    (p.add z').eventually (gt_mem_nhds (by simpa using dy))] with w lower upper F q bd
  change f i < w.1 - m * |w.2-w.1| at lower
  change w.1 + m * |w.2-w.1| < f j at upper
  have bnd (k) (a : k ∈ I) : |F k * (w.2-w.1)| ≤ m * |w.2-w.1| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bd k a).le (abs_nonneg _)
  exact c.intermediate_value₂ mi mj u (continuousOn_const.add (q.mul continuousOn_const))
    (lower.le.trans (by rw [sub_eq_add_neg]; exact add_le_add le_rfl (abs_le.mp (bnd _ mi)).1))
    ((add_le_add le_rfl (abs_le.mp (bnd _ mj)).2).trans upper.le)

theorem matched_test (n : depth J K t q < 0) (fu : front J K q u) (fv : front J K q v)
    (du : depth J K t u ≠ 0) (dv : depth J K t v ≠ 0)
    (hq : proj J K t q = (x,g x)) (hu : proj J K t u = (z,g z))
    (hv : proj J K t v = (y,g y))
    (eq : z = x + factor J K t q v / factor J K t q u * (y-x))
    (e : σ * ((proj J K q u).2 - (proj J K q v).2) ≤ m * |(proj J K q u).1 - (proj J K q v).1|) :
    σ * (factor J K t q u*(g z-g x) - factor J K t q v*(g y-g x)) ≤ 0 := by
  have a : factor J K t q u * (z-x) = factor J K t q v*(y-x) := by
    rw [eq,add_sub_cancel_left,← mul_assoc,mul_div_cancel₀ _ (show factor J K t q u ≠ 0 from mul_ne_zero du fu.pos.ne')]
  simpa only [read n.ne du fu,read n.ne dv fv,hq,hu,hv,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    add_sub_add_left_eq_sub,a,sub_self,abs_zero,mul_zero] using e

end
end Tame.Angle

end
