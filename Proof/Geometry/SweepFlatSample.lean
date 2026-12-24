module

public import SweepThresholdCoherent
public import SweepFlatAnchor
public import SweepTripleLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.flat (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p}) :
    ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I →
      K.curve e - P ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p} := by
  let U := longitudinal r.A r.W r.Z p
  let D := unitAxis U
  have hl : 0 < along D U := (along_axis r.nonzero).trans_gt (norm_pos_iff.mpr r.nonzero)
  obtain ⟨j,pos⟩ := transverse_positive off
  let x := across D j
  have ax : x U = 0 := across_axis r.nonzero j
  have on := A.pin.left.on_plane (A.left_closed.mem_of_tendsto r.ca
    (Eventually.of_forall fun i => c.anchors _))
  have hu : E.H U = 0 := by
    have eq := E.diff on c.planeP
    rw [r.fixed_position c.fixed,add_sub_cancel_left,map_smul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (zero_lt_one.trans r.order.1).ne'
  obtain ⟨Y,hy,side⟩ := (c.behind hl ax pos).1.2
  have ht := E.diff c.planeP (A.pin.right.on_plane (c.rear.inside hy))
  filter_upwards [(c.flat_anchor mix no hl ax pos).1] with e hit hi
  exact Arc.lateral_zero E.nonzero hu r.nonzero ax ht side.ne'
    (E.diff c.planeP (A.pin.left.on_plane hi)) (hit hi)

end
end Tame.Ray.Box.Mixed.Sweep

end
