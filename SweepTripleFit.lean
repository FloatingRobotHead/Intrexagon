module

public import SweepTripleUniform
public import SweepTripleLimits
public import Tame.SixTimes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Split Lift
noncomputable section

def frame (K : Knot) (t : Clock) := fun j : Fin 4 => K.curve (t (frameIndex j))

def hit (K : Knot) (t : Clock) (b : Bool) := K.curve (t (if b then 5 else 2))

variable {K : Knot} {c p μ : ℝ} {t : Clock}

def reference (c p μ : ℝ) (B : Fin 4 → Space) (b : Bool) (r : ℝ) :=
  ideal (B 0) (B 2) (B 3) b p μ (stationFactor c (B 0) (B 2) r)

def close (K : Knot) (c p μ : ℝ) (t : Clock) (b : Bool) (r : ℝ) : Prop :=
  ‖hit K t b - reference c p μ (frame K t) b r‖ ≤ μ^2

theorem common_frame {u w : Clock} {b : Bool} {a v g : ℝ}
    (P : close K c p μ t b a) (V : close K c p μ u (!b) v) (G : close K c p μ w b g)
    (uv : frame K u = frame K t) (wv : frame K w = frame K t) :
    let B := frame K t
    Approximates (B 0) (longitudinal (B 0) (B 2) (B 3) p) (transverse (B 2) (B 3) b)
      (hit K t b) (hit K u (!b)) (hit K w b) μ (stationFactor c (B 0) (B 2) a)
      (stationFactor c (B 0) (B 2) v) (stationFactor c (B 0) (B 2) g) := by
  unfold close at V G
  rw [uv] at V
  rw [wv] at G
  unfold reference at V
  rw [ideal_other] at V
  exact ⟨P,V,G⟩

end
end Tame.Ray.Box.ScaleArray.Sweep

end
