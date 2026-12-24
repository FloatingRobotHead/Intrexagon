module

public import Intrexagon.TransTangent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {S : Set R3} {x : R3} {E : R3 ≃ₜ R3}

theorem fits_near (p : PL.Both E) (m : Sides.LocalPlane S E x) :
    ∃ A : Set Code, A.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ S → ∃ k ∈ A, Fits S y k E := by
  let D := closedBall x 1
  obtain ⟨F,f,h⟩ := p.1 D (isCompact_closedBall _ _)
  have u : D ⊆ closure (interior D) := by
    rw [show D = closedBall x 1 from rfl,interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]
  let B := {a ∈ F | Injective a}
  have b : B.Finite := f.sep _
  have w (z) (t : z ∈ D) : ∃ a ∈ B, E z = a z := by
    obtain ⟨a,l,i,r⟩ := invertible_at E.continuous.continuousOn E.injective.injOn u f h z t
    exact ⟨a,⟨l,i⟩,r⟩
  refine ⟨B ×ˢ (𝒫 B),b.prod b.powerset,?_⟩
  filter_upwards [ball_mem_nhds x one_pos,eventually_eventually_nhds.mpr m] with y j q s
  have l : D ∈ 𝓝 y := closedBall_mem_nhds_of_mem j
  have t := mem_of_mem_nhds l
  obtain ⟨a,g,e⟩ := w _ t
  let C := {r ∈ B | E y = r y}
  have k : C ⊆ B := fun _ h => h.1
  refine ⟨(a,C),⟨g,k⟩,p,q,?_,⟨g,e⟩,b.subset k,fun _ r => r.1.2,?_⟩
  · intro r l
    exact ⟨l.2.symm.trans e,by rw [← l.2]; exact q.self_of_nhds.mp s⟩
  filter_upwards [active E.continuous.continuousOn t b,l] with z v i
  obtain ⟨r,j,u⟩ := w _ i
  exact ⟨r,⟨j,v _ j i u⟩,u⟩

def Family (S : Set R3) (A : Set Code) := ∀ x ∈ S, ∃ k ∈ A, ∃ E, Fits S x k E

theorem finite_tangents (p : Round S) : ∃ A : Set Code, A.Finite ∧ Family S A := by
  have t (x : S) : ∃ (A : Set Code) (U : Set R3), A.Finite ∧ IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ U, y ∈ S → ∃ k ∈ A, ∃ E, Fits S y k E := by
    obtain ⟨E,b,_,q⟩ := p.chart x.property
    obtain ⟨A,a,r⟩ := fits_near b q
    obtain ⟨U,s,o,m⟩ := _root_.mem_nhds_iff.mp r
    refine ⟨A,U,a,o,m,fun y h l => ?_⟩
    obtain ⟨k,i,j⟩ := s h l
    exact ⟨k,i,E,j⟩
  choose A U a o m r using t
  obtain ⟨s,q⟩ := p.compact.elim_finite_subcover U o
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,m _⟩)
  refine ⟨⋃ i ∈ (s : Set S), A i,s.finite_toSet.biUnion (fun i _ => a i),?_⟩
  intro x h
  obtain ⟨i,j,u⟩ := mem_iUnion₂.mp (q h)
  obtain ⟨k,b,e⟩ := r i _ u h
  exact ⟨k,mem_iUnion₂.mpr ⟨i,j,b⟩,e⟩

end
end Tame.Transverse

end
