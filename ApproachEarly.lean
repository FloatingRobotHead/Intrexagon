module

public import SweepFlatSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.eventually_after (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    {l X : Space →ₗ[ℝ] ℝ} (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev))
    (outside : ∃ᶠ i in atTop, (z (r.φ i)).V ∉ A.J) :
    ∀ᶠ i in atTop, if rev then u 1 < v i 1 else v i 1 < u 1 := by
  have qUp := (c.flat_anchor mix no hl ax hd).2
  have zero := (c.stations hl ax).1
  have ct := tendsto_pi_nhds.mp c.cv 1
  filter_upwards [qUp,c.positions] with j up before
  have ne : v j 1 ≠ u 1 := by intro e; rw [e,zero] at up; exact lt_irrefl _ up
  by_contra fail
  have early : ∀ᶠ i in atTop, if rev then v j 1 < v i 1 else v i 1 < v j 1 := by
    cases rev
    · exact ct.eventually_lt_const ((not_lt.mp fail).lt_of_ne ne.symm)
    exact ct.eventually_const_lt ((not_lt.mp fail).lt_of_ne ne)
  have plane : K.curve (v j 1) ∈ A.P := by rw [c.q]; exact (c.on _).1
  obtain ⟨i,out,miss,pos,past⟩ := (outside.and_eventually
    ((c.above mix no hl ax hd plane up).and (c.positions.and early))).exists
  obtain ⟨f,hf,bad⟩ := miss (.inr (by rw [c.q]; exact out))
  rw [pos.2.2.2] at bad
  exact bad (c.insert_rear before.1 past pos.2.1 pos.2.2.1 f hf)

end
end Tame.Ray.Box.Mixed.Sweep

end
