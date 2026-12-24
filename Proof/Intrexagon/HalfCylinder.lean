module

public import Intrexagon.GateShadow
public import Intrexagon.PushTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {e i j l z δ : ℝ} {f : ℝ → Strip} {u : Z} {M : Strip ≃ₜ Strip}
variable {a d ρ : ℝ}
variable {I : Set ℝ} {G : Z ≃ₜ Z} {η : ℝ}

structure HalfCylinder (f : ℝ → Strip) (I : Set ℝ) (z : ℝ)
    (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip) : Prop where
  ap : PL.Made M
  height : ∀ x, (M x).1 = x.1
  top : ∀ x : Strip, z ≤ x.1 → M x = x
  low : ∀ i ∈ I, (f i).1 < z → (M (f i)).2 = G (f i).2

theorem HalfCylinder.thin (m : HalfCylinder f I z G M) (c : ContinuousOn f I)
    (conv : OrdConnected I) (q : ∀ v, Thin f I v) :
    ∀ v, Thin (M ∘ f) I v := by
  apply Clear.thin_of_changed conv q
  intro i mi n
  have l := lt_of_not_ge fun e => n (m.top (f i) e)
  refine ⟨G,?_⟩
  filter_upwards [self_mem_nhdsWithin,(c.fst i mi).eventually (gt_mem_nhds l)] with j h t
    using m.low j h t

theorem MissHeight.room (w : MissHeight f I u z) (k : IsCompact I) (c : ContinuousOn f I) :
    ∃ η > 0, ∀ i ∈ I, dist (f i).2 u < η → η ≤ |z - (f i).1| := by
  have v : (z,u) ∉ f '' I := by
    rintro ⟨i,m,e⟩
    exact w _ m (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨η,p,g⟩ := Metric.mem_nhds_iff.mp
    ((k.image_of_continuousOn c).isClosed.isOpen_compl.mem_nhds v)
  refine ⟨η,p,fun i m d => le_of_not_gt fun h => ?_⟩
  have y : f i ∈ ball (z,u) η := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by rw [dist_comm,Real.dist_eq]; exact h,d⟩
  exact g y (mem_image_of_mem f m)

theorem below_cylinder (gap : ∀ i ∈ I, dist (f i).2 u < η → η ≤ |z - (f i).1|)
    (ap : PL.Made G) (s : Supported G u ρ) (p : 0 < ρ) (y : ρ ≤ η) (w : 2*ρ < δ) :
    ∃ M, HalfCylinder f I z G M ∧ Stack.Small M δ := by
  let a (t : ℝ) := max 0 (min 1 ((z-t)/η))
  have pη := p.trans_le y
  have bound (t) : |a t| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ a t from le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨M,g,e⟩ := s.taper ap p (show Continuous a by unfold a; fun_prop)
    (fun t => le_max_left _ _)
  refine ⟨M,⟨g,fun x => by rw [e,tube],?_,?_⟩,?_⟩
  · intro x h
    have q : a x.1 = 0 := max_eq_left
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pη.le))
    rw [e,tube,q]
    simp [pinch]
  · intro i m l
    rw [e,tube]
    change pinch G u (a (f i).1) (f i).2 = _
    rcases lt_or_ge (dist (f i).2 u) ρ with h|h
    · have g0 := gap i m (h.trans_le y)
      rw [abs_of_pos (sub_pos.mpr l)] at g0
      have v := (one_le_div pη).mpr g0
      rw [show a (f i).1 = 1 by unfold a; rw [min_eq_left v,max_eq_right zero_le_one],pinch_one]
    rw [s.pinch_fixed (bound _) h,s _ h]
  intro x
  rw [e,tube,Prod.dist_eq,max_lt_iff,dist_self]
  refine ⟨by linarith,?_⟩
  exact (s.pinch_bound p x.2 (a x.1)).trans_lt
    ((mul_le_of_le_one_left (by positivity) (bound _)).trans_lt w)

end
end Tame.Tip

end
