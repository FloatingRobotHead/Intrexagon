module

public import Intrexagon.Certificate
public import Intrexagon.CloseBall
public import Intrexagon.ViewSet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Turn Metric Stack
noncomputable section

def BoxAt (K : Knot) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (G : Space ≃ₜ Strip) (a b : ℝ), PL.Made G ∧
    a < t ∧ t < b ∧ b < a+1 ∧
    (∀ y, ‖G y‖ ≤ 1 → dist y (K.curve t) < ε) ∧
    (∀ u ∈ Ico a (a+1),
      (‖G (K.curve u)‖ < 1 ↔ a < u ∧ u < b) ∧
      (‖G (K.curve u)‖ ≤ 1 ↔ u ≤ b))

variable {K : Knot} {t : ℝ}

theorem BoxAt.regular (h : BoxAt K t) : RegularAt K t := by
  intro ε pos
  obtain ⟨G,a,b,_,at',tb,ba,near,f⟩ := h ε pos
  obtain ⟨B,g⟩ := round_box
  exact ⟨G.trans B,a,b,at',tb,ba,fun y e => near y ((g _).2.mp e),
    fun i hi => ⟨(g _).1.trans (f i hi).1,(g _).2.trans (f i hi).2⟩⟩

def ChartCriterion : Prop :=
  ∀ K : Knot, ¬ HasTrefoilHexagon K → (∀ t, BoxAt K t) → IsTame K

def BoxTrace : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ HasTrefoilHexagon K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → ∃ J ⊆ I, Window K t J ∧ Planar K t J

def LineReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ HasTrefoilHexagon K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → StraightViewer K t I →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ I, Returns K t p

def PlaneReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ HasTrefoilHexagon K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → Planar K t I →
    ∀ C : Set ℝ, ViewSet K I C →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ C, Returns K t p

theorem boxes_of_views (angle : BoxTrace) (line : LineReturns) (plane : PlaneReturns)
    (absent : ¬ HasTrefoilHexagon K) (t : ℝ) : BoxAt K t := by
  by_contra fail
  refine two_planes K t ?_
  intro I w
  obtain ⟨J,s,v,g⟩ := angle K t absent fail I w
  rcases v.viewers with h|⟨C,c⟩
  · obtain ⟨sep,p,m,r⟩ := line K t absent fail J v h
    exact ⟨sep,p,s m,r⟩
  obtain ⟨sep,p,m,r⟩ := plane K t absent fail J v g C c
  exact ⟨sep,p,s (c.inside m),r⟩

def SignedBoxTrace : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ Minor.HasCertificate K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → ∃ J ⊆ I, Window K t J ∧ Planar K t J

def SignedLineReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ Minor.HasCertificate K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → StraightViewer K t I →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ I, Returns K t p

def SignedPlaneReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ Minor.HasCertificate K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → Planar K t I →
    ∀ C : Set ℝ, ViewSet K I C →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ C, Returns K t p

theorem signed_boxes (angle : SignedBoxTrace) (line : SignedLineReturns) (plane : SignedPlaneReturns)
    (absent : ¬ Minor.HasCertificate K) (t : ℝ) : BoxAt K t := by
  by_contra fail
  refine two_planes K t ?_
  intro I w
  obtain ⟨J,s,v,g⟩ := angle K t absent fail I w
  rcases v.viewers with h|⟨C,c⟩
  · obtain ⟨sep,p,m,r⟩ := line K t absent fail J v h
    exact ⟨sep,p,s m,r⟩
  obtain ⟨sep,p,m,r⟩ := plane K t absent fail J v g C c
  exact ⟨sep,p,s (c.inside m),r⟩

end
end Tame.View

end
