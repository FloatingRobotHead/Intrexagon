module

public import Intrexagon.AngularChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y z u v w r s : ℝ} {D E F V W : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph

def Unconfined (K : Knot) (D : Set ℝ) : Prop :=
  ∀ Q : Set D, IsOpen Q → Q.Nonempty → ∀ F : View.Form, F ≠ 0 →
    ∀ b : ℝ, ∃ q ∈ Q, F (K.curve q) ≠ b

def Aligned (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) : Prop :=
  (∀ p ∈ D, J.Y (ray K t p) ≠ 0) ∧
    ((∀ p ∈ D, ∀ q ∈ D, J.Y (K.curve p - K.curve q) = 0) ∨ Unconfined K D)

variable {Q : Set D} {G : ℝ → Pt}

theorem enclosed (h : MinimalCover G D C) (o : IsOpen Q) (m : Q.Nonempty) :
    ∃ U : Set Pt, IsOpen U ∧ (U ∩ C).Nonempty ∧
      ∀ p : D, G p ∈ closure (U ∩ C) → p ∈ Q := by
  obtain ⟨y,g⟩ := h.fiber_inside o m
  have n : y ∉ h.map '' Qᶜ := by rintro ⟨i,v,e⟩; exact v (g i e)
  obtain ⟨V,v,e⟩ := isOpen_induced_iff.mp (h.closed _ o.isClosed_compl).isOpen_compl
  have a : y.val ∈ V := by
    change y ∈ (Subtype.val : C → Pt) ⁻¹' V
    rw [e]; exact n
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (v.mem_nhds a)
  let U := Metric.ball y.val (r/2)
  have k : closure U ⊆ V := (Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (half_lt_self hr))).trans b
  refine ⟨U,Metric.isOpen_ball,⟨y,Metric.mem_ball_self (half_pos hr),y.property⟩,?_⟩
  intro p hp
  have c : h.map p ∈ (Subtype.val : C → Pt) ⁻¹' V :=
    k (closure_mono inter_subset_left hp)
  rw [e] at c
  exact by_contra fun z => c (mem_image_of_mem _ z)

end
end Tame.Angle

end
