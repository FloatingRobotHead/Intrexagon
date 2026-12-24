module

public import SweepLimitCross
public import MixedMarker
public import SweepThresholdLimit
public import SweepLimitOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ} {C : Set Space} {P : Space}
    {l x : Space →ₗ[ℝ] ℝ}

variable {s : Limit p rev μ z}

private theorem Coherent.block (c : Coherent A E rev P s v u)
    (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < x (transverse s.W s.Z rev))
    {e : ℝ} (he : K.curve e ∈ A.P) {q : ℕ → ℝ} (hq : ∀ i, K.curve (q i) ∈ A.P)
    (cv : Tendsto q atTop (𝓝 (u 1)))
    (sg : ∀ᶠ i in atTop, 0 < x (K.curve e-P) *
      (slope l x P (K.curve (q i)) - slope l x P (K.curve (v i 4)))) :
    ∀ᶠ i in atTop, K.curve e ∉ A.J ∨ K.curve (q i) ∉ A.J →
      Access K E (-1) (K.curve (q i)) ∨ Access K E 1 (K.curve (v i 4)) →
      ∃ f ∈ uIcc (u 2) (u 3), ¬ FiveOrder ![e,q i,f,v i 4,v i 5] := by
  obtain ⟨w,g,sub,axis⟩ := c.axis_contact hl ax hd
  obtain ⟨aq,ag,hv,ht⟩ := c.stations hl ax
  have cross := axis.deviation_point (H := E.H) (d := E.d) (e := e)
    (p := fun i => v i 5) c.t aq ag hv ht cv (tendsto_pi_nhds.mp c.cv 4)
  filter_upwards [cross,sg] with i hit side out signs
  rw [mul_comm] at side
  obtain ⟨f,hf,blocked⟩ := hit side
  refine ⟨f,sub hf,fun ord => ?_⟩
  have fj : K.curve f ∈ A.J := c.rear.inside (mem_image_of_mem _ (sub hf))
  have hg : K.curve (v i 4) ∈ A.P := by rw [c.g]; exact (c.on _).2
  exact no (blocked (mix.signed_five ord fj he (hq i) hg
    ((c.t i).symm ▸ c.planeP) ((c.t i).symm ▸ c.pos) out signs))

theorem Coherent.above (c : Coherent A E rev P s v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < x (transverse s.W s.Z rev))
    {e : ℝ} (he : K.curve e ∈ A.P) (up : 0 < x (K.curve e-P)) :
    ∀ᶠ i in atTop, K.curve e ∉ A.J ∨ K.curve (v i 1) ∉ A.J →
      ∃ f ∈ uIcc (u 2) (u 3), ¬ FiveOrder ![e,v i 1,f,v i 4,v i 5] := by
  have hq (i) : K.curve (v i 1) ∈ A.P := by rw [c.q]; exact (c.on _).1
  have same := s.tracks.same_side l x hl s.order.1.le s.order.2.1 s.order.2.2 ax hd
  refine (c.block mix no hl ax hd he hq (tendsto_pi_nhds.mp c.cv 1) ?_).mono ?_
  · filter_upwards [same] with i hi
    rw [c.fixed] at hi
    rw [c.q,c.g]
    exact mul_pos up (sub_pos.mpr hi.2.2.2.2)
  exact fun i miss out => miss out (by rw [c.q,c.g]; exact c.danger _)

theorem Coherent.flat_anchor (c : Coherent A E rev P s v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < x (transverse s.W s.Z rev)) :
    (∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → x (K.curve e-P) = 0) ∧
    ∀ᶠ i in atTop, 0 < x (K.curve (v i 1)-P) := by
  obtain ⟨B,near,ordered⟩ := c.rear_order
  have upper : ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → x (K.curve e-P) ≤ 0 := by
    filter_upwards [near] with e he hi
    by_contra! up
    obtain ⟨i,miss,lift⟩ :=
      ((c.above mix no hl ax hd (A.pin.left.on_plane hi) up).and ordered).exists
    obtain ⟨f,hf,bad⟩ := miss (.inl (A.pin.left.outside A.pin.right mix.distinct hi))
    exact bad (lift e he _ right_mem_uIcc f hf)
  have same := s.tracks.same_side l x hl s.order.1.le s.order.2.1 s.order.2.2 ax hd
  have pos : ∀ᶠ i in atTop, 0 < slope l x P (K.curve (v i 4)) ∧ 0 < x (K.curve (v i 1)-P) := by
    filter_upwards [(tendsto_pi_nhds.mp c.cv 0).eventually upper,
      same] with i hi hs
    rw [c.fixed] at hs
    have side := hi (by rw [c.a]; exact c.anchors _)
    rw [c.a] at side
    have hg := pos_of_mul_neg_left ((sub_pos.mp hs.2.2.2.1).trans_le side) hs.1.le
    rw [c.g,c.q]
    exact ⟨hg,(div_pos_iff_of_pos_right hs.2.1).mp (hg.trans hs.2.2.2.2)⟩
  refine ⟨?_,pos.mono fun _ h => h.2⟩
  have cq := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)
  have qOn : K.curve (u 1) ∈ A.P :=
    (listed_closed A.pin.listed).mem_of_tendsto cq (Eventually.of_forall fun i => by
      change K.curve (v i 1) ∈ A.P
      rw [c.q]; exact (c.on _).1)
  have signs : ∀ᶠ i in atTop,
      Access K E (-1) (K.curve (u 1)) ∨ Access K E 1 (K.curve (v i 4)) := by
    by_cases red : Access K E (-1) (K.curve (u 1))
    · exact Eventually.of_forall fun _ => Or.inl red
    filter_upwards [cq.eventually ((access_compact K E (-1)).isClosed.isOpen_compl.eventually_mem red)]
      with i hi
    change ¬ Access K E (-1) (K.curve (v i 1)) at hi
    rw [c.q] at hi
    rw [c.g]
    exact Or.inr ((c.danger _).resolve_left hi)
  filter_upwards [near,upper] with e he hi first
  apply le_antisymm (hi first)
  by_contra! neg
  have sg : ∀ᶠ i in atTop, 0 < x (K.curve e-P) *
      (slope l x P (K.curve (u 1)) - slope l x P (K.curve (v i 4))) := by
    filter_upwards [pos] with i h
    rw [ScaleArray.Sweep.slope,(c.stations hl ax).1,zero_div,zero_sub]
    exact mul_pos_of_neg_of_neg neg (neg_lt_zero.mpr h.1)
  obtain ⟨i,miss,lift,sign⟩ := ((c.block mix no hl ax hd (A.pin.left.on_plane first)
    (q := fun _ => u 1) (fun _ => qOn) tendsto_const_nhds sg).and (ordered.and signs)).exists
  obtain ⟨f,hf,bad⟩ := miss (.inl (A.pin.left.outside A.pin.right mix.distinct first)) sign
  exact bad (lift e he _ left_mem_uIcc f hf)

end
end Tame.Ray.Box.Mixed.Sweep

end
