module

public import Intrexagon.OrdinaryBase
public import Intrexagon.FixedFiber

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

structure OrdinaryData (J : Camera) (K : Knot) (p L t R A b C : ℝ)
    (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) : Prop where
  target : Target J K p L t R
  survey : OrdinaryBase J K p
  dust : Graph.CleanPlane J K p
  endpoints : (A = L ∧ C = t) ∨ (A = t ∧ C = R)
  source : CutSource J K p .plane A b C P Q ∨
    (P = Ioc b C ∧ Q = Ico A b ∧ proj J K p C ≠ proj J K p b ∧
      ∃ d ∈ Ioo b C, TerminalB J K p .plane (Ico A C) b d)
  frame : HalfFrame f A b C t P Q F
  pin : f t ∈ F ∨ t ∈ Q
  center : f t ∈ F → (f t).2 ∉ ErrorFootprint f P Q
  apart : (f b).2.2 ≠ 0 → (f t).2 ≠ (f b).2
  traces : Traced J K p f (Icc A C) P Q
  weak : WeakErrors f (Icc A C) P Q
  fiber : CutFiber J K p f (Icc A C) P Q b

def OrdinaryMoves : Prop :=
  ∀ {J K p L t R A b C f P Q F}, OrdinaryData J K p L t R A b C f P Q F →
    (ErrorFootprint f P Q).Nonempty → OpenMotion f A C P Q F

def TwoCutMoves : Prop :=
  ∀ {J K p t m}, Survey J K p t m → ¬ View.BoxAt K t → Split J K p →
    Dust J K p m → Comparisons J K p t m

end
end Tame.Level

end
