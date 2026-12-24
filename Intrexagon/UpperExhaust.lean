module

public import Intrexagon.SoloExhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b d i j k x y L r : ℝ} {f : ℝ → Strip} {B : Set ℝ} {F : Set Strip}
  {M : Strip ≃ₜ Strip} {u v : Z}

structure Ascent (f : ℝ → Strip) (L r t : ℝ) : Prop where
  cut : r ∈ Ioo L t
  cont : ContinuousOn f (Icc L t)
  inj : InjOn f (Icc L t)
  thin : ∀ v, Thin f (Icc L t) v
  small : Graph.Thin (bad f (Icc L t) (adverse f (Ioo r t) (Ico L r)))
  zero : (f t).1 = 0
  negative : ∀ i ∈ Ico L t, (f i).1 < 0

abbrev SkyAt (f : ℝ → Strip) (L r t b : ℝ) (X B : Set ℝ) :=
  ReservedAt f (Icc L t) (Ioo r t) (Ico L r) b X abovePlane B

end
end Tame.Level

end
