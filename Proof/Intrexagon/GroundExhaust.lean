module

public import Intrexagon.SoloExhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b d i j k x y r R : ℝ} {f : ℝ → Strip} {B : Set ℝ} {F : Set Strip}
  {M : Strip ≃ₜ Strip} {u v : Z}

structure Landing (f : ℝ → Strip) (t r R : ℝ) : Prop where
  cut : r ∈ Ioo t R
  cont : ContinuousOn f (Icc t R)
  inj : InjOn f (Icc t R)
  thin : ∀ v, Thin f (Icc t R) v
  small : Graph.Thin (bad f (Icc t R) (adverse f (Ioo t r) (Ioc r R)))
  zero : (f t).1 = 0
  positive : ∀ i ∈ Ioc t R, 0 < (f i).1

abbrev GroundAt (f : ℝ → Strip) (t r R b : ℝ) (X B : Set ℝ) :=
  ReservedAt f (Icc t R) (Ioo t r) (Ioc r R) b X belowPlane B

end
end Tame.Level

end
