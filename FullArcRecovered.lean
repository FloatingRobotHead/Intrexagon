module

public import FullArcLimit
public import ArcSide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool} {m k : ℕ}
    {z : (A.test m 0 k).S} {x : Fin 5 → ℝ}

theorem Stage.recovered (h : Stage A E rev z x)
    (same : A.I = A.J) (full : FullArc K A.P A.I E a b) :
    let w := initialTime rev a b
    let u := finalTime rev a b
    let g := liftedTime rev u x
    Arc.Ends K E.H E.d w u (g 4) ∧ Arc.Across w (g 3) (g 2) (g 1) u (g 4) ∧
    K.curve u = K.curve (x 0) ∧ (∀ j, K.curve (g j) = K.curve (x j)) ∧
    Triangle.Narrow (K.curve u) (K.curve (g 1)) (K.curve (g 2)) (K.curve (g 3))
      (K.curve (g 4)) (A.narrowBound m) ∧
    ∀ (X : Space →ₗ[ℝ] ℝ) (Y : Space), E.H Y = 0 → X Y = 1 →
      X (K.curve (g 4)-K.curve u) = 0 → X (K.curve (g 2)-K.curve u) ≠ 0 := by
  intro w u g
  obtain ⟨_,pl,st⟩ := h.rebuilt
  obtain ⟨ends,order,eu,eq⟩ := h.marked.lifted same full h.rebuilt.1 h.front h.last h.rear h.safe
  refine ⟨ends,order,eu,eq,?_,?_⟩
  · unfold g u
    rw [eu,eq,eq,eq,eq]
    exact h.narrow
  intro X Y hy xy xv
  let M := K.curve (x 0) + E.n
  have off : E.H M ≠ E.d := by simp [M,pl,E.normalized]
  unfold g u at xv ⊢
  rw [eq,eu] at xv ⊢
  exact h.narrow.off (st M off).2 off (pl 0) (pl 2) (pl 3) hy xy xv

end
end Tame.Ray.Box.Common

end
