module

public import FlatLimitBracket

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {w g ep en e : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

private theorem FlatBracket.side (h : FlatBracket A P u w g ep en l D X)
    (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    (plane : P ∈ A.P) (pos : Access K E 1 P) (hi : K.curve e ∈ A.I)
    (order : ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ∀ f ∈ uIcc w g,
      FiveOrder ![e,q.1,f,q.2,u 5]) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ¬ (K.curve q.1 ∈ A.P ∧ K.curve q.2 ∈ A.P ∧
      (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) ∧
      0 < (slope D X P (K.curve q.1) - slope D X P (K.curve q.2)) * X (K.curve e-P)) := by
  have cross := h.axis.deviation_point (H := E.H) (d := E.d) (e := e)
    (F := 𝓝 (u 1,u 4)) (p := fun _ => u 5) (fun _ => h.fixed)
    h.ax h.bx h.va h.vb (continuous_fst.tendsto _) (continuous_snd.tendsto _)
  have out := A.pin.left.outside A.pin.right mix.distinct hi
  filter_upwards [order,cross] with i ord hit
  rintro ⟨onA,onB,signs,dev⟩
  obtain ⟨f,hf,blocked⟩ := hit dev
  exact no (blocked (mix.signed_five (ord f hf) (h.rear f hf)
    (A.pin.left.on_plane hi) onA onB (h.fixed.symm ▸ plane) (h.fixed.symm ▸ pos)
    (Or.inl out) signs))

theorem Coherent.flat_slopes (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K) (h : FlatBracket A P u w g ep en l D X) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), 0 < D (K.curve q.1-P) ∧ 0 < D (K.curve q.2-P) ∧
      (K.curve q.1 ∈ A.P → K.curve q.2 ∈ A.P →
       (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) →
       slope D X P (K.curve q.1) = slope D X P (K.curve q.2)) := by
  have side₁ := h.side mix no c.planeP c.pos h.pos.1
    (h.order.mono fun _ ord f hf => (ord f hf).1)
  have side₂ := h.side mix no c.planeP c.pos h.neg.1
    (h.order.mono fun _ ord f hf => (ord f hf).2)
  have ct : Continuous (fun a => D (K.curve a-P)) :=
    D.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  filter_upwards [side₁,side₂,
    ((ct.comp continuous_fst).tendsto (u 1,u 4)).eventually_const_lt h.va,
    ((ct.comp continuous_snd).tendsto (u 1,u 4)).eventually_const_lt (h.va.trans h.vb)]
    with q hp hn ha hb
  refine ⟨ha,hb,?_⟩
  intro onA onB sig
  apply le_antisymm
  · exact le_of_not_gt fun lt => hp ⟨onA,onB,sig,mul_pos (sub_pos.mpr lt) h.pos.2⟩
  exact le_of_not_gt fun lt => hn ⟨onA,onB,sig,mul_pos_of_neg_of_neg (sub_neg.mpr lt) h.neg.2⟩

end
end Tame.Ray.Box.Mixed.Sweep

end
