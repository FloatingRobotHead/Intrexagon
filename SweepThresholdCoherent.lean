module

public import SweepThresholdTopology
public import SweepRearDiagonal
public import SweepSequence
public import SweepLimitBehind

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ}

namespace Sweep

structure Coherent (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (P : Space)
    {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple} (r : Limit p rev μ z)
    (v : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ) : Prop where
  hp : 0 < p
  hs : p < 1
  fixed : ∀ i, (z i).P = P
  planeP : P ∈ A.P
  anchors : ∀ i, (z i).A ∈ A.I
  on : ∀ i, (z i).V ∈ A.P ∧ (z i).G ∈ A.P
  pos : Access K E 1 P
  danger : ∀ i, Access K E (-1) (z i).V ∨ Access K E 1 (z i).G
  cv : Tendsto v atTop (𝓝 u)
  ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1
  a : ∀ i, K.curve (v i 0) = (z (r.φ i)).A
  q : ∀ i, K.curve (v i 1) = (z (r.φ i)).V
  g : ∀ i, K.curve (v i 4) = (z (r.φ i)).G
  t : ∀ i, K.curve (v i 5) = P
  contacts : K.curve (u 0) = r.A ∧ K.curve (u 1) = r.A + r.v • longitudinal r.A r.W r.Z p ∧
    K.curve (u 4) = r.A + r.g • longitudinal r.A r.W r.Z p ∧ K.curve (u 5) = P
  rear : RearLimit K A.J u r.W r.Z P

theorem Coherent.behind {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    (c : Coherent A E rev P r v u) {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev)) :
    ((∃ B ∈ K.curve '' uIcc (u 2) (u 3), X (B-P) < 0) ∧
      (∃ B ∈ K.curve '' uIcc (u 2) (u 3), 0 < X (B-P))) ∧
    ∀ F ∈ K.curve '' uIcc (u 2) (u 3), X (F-P) = 0 → l (F-P) < 0 := by
  have eq {Y : Space} (h : Y ∈ A.P) : E.H Y = E.d := by
    rw [E.plane] at h
    exact h
  have off : E.H (P + E.n) ≠ E.d := by
    rw [map_add,eq c.planeP,E.normalized]
    exact ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
  exact r.behind c.hp c.hs c.fixed off (eq c.planeP)
    (fun _ h => eq (A.pin.right.on_plane (c.rear.inside h))) c.rear.rear c.rear.tip
    hl ax hd c.rear.clear

end Sweep

end
end Tame.Ray.Box.Mixed

end
