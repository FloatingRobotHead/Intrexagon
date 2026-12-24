module

public import Intrexagon.TypicalViewer
public import Intrexagon.ClopenPieces
public import Intrexagon.PairActivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Support Chord Level
noncomputable section

def weak (J : Camera) (K : Knot) (p : ℝ) (D : Set ℝ) : Set Pt :=
  {u | ∃ i ∈ D, ∃ j, Bond J K p i j ∧ ¬ OrdinaryFull J K p i j ∧ proj J K p i = u}

def ordinary (J : Camera) (K : Knot) (p : ℝ) : Set ℝ :=
  {i | (proj J K p i).2 ≠ 0}

def SparsePlane (J : Camera) (K : Knot) (p : ℝ) :=
  Thin (weak J K p (ordinary J K p))

variable {J : Camera} {K : Knot} {D : Set ℝ} {Y : Type} [MetricSpace Y]
  {ξ : Y → ℝ} {r : Y}

theorem Typical.small (h : Typical J K ξ r) (f : Faithful J) (c : Continuous ξ)
    (away : ∀ a b : ℚ, (b:ℝ) ≠ 0 → ∀ S ⊆ D, Avoids (look J a b) K (ξ r) S)
    (nh : ∀ i ∈ D, front J K (ξ r) i → D ∈ 𝓝 i) : Thin (weak J K (ξ r) D) := by
  refine thin_of_boxes (fun w : BoxCode × BoxCode => common J K (ξ r) (times w.1) (times w.2)) ?_
  rintro _ ⟨i,m,j,k,w,rfl⟩
  obtain ⟨A,B,g⟩ := h.box f c k.low k.high k.same k.lt.ne w (nh i m k.low) away
  exact ⟨(A,B),g⟩

theorem Typical.planar (h : Typical J K ξ r) (f : Faithful J) (c : Continuous ξ)
    (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ q, J.Y (K.curve (ξ q) - K.curve (ξ r)) = 0) :
    SparsePlane J K (ξ r) := by
  apply h.small f c
  · intro a b nz S sub
    apply h.plane.avoids l (faithful_look f a nz)
    · intro q
      simp [look,flat]
    intro i m
    rw [proj_look]
    exact mul_ne_zero (inv_ne_zero nz) (sub m)
  intro i m hi
  exact (hi.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne m

end
end Tame.Graph

end
