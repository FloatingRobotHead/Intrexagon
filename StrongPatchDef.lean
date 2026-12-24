module

public import StrongAnchor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot}

structure Removed (D : ConeTest K) (Z : Set FourPoints) : Prop where
  compact : IsCompact Z
  saturated : ∀ Q ∈ Support.planes K, ∀ C ⊆ InSection K Q, IsConnected C →
    (C ∩ (D.B ∩ Z)).Nonempty → Disjoint C (D.B \ Z)
  remove : ∃ F : Field, (∀ i, Continuous (F i)) ∧
    (∀ i v, ∀ r ∈ Icc 0 (lastStation K), ‖F i (v,r)‖ ≤ D.η / 2) ∧
    (∀ i v, v ∉ Z → ∀ r, F i (v,r) = 0) ∧
    ∀ z ∈ D.shifted F 1, vertices K D.w z.1 ∉ Z

theorem Removed.closed {D : ConeTest K} {Z : Set FourPoints} (r : D.Removed Z) :
    IsClosed (D.B \ Z) := by
  obtain ⟨F,cf,_,off,avoid⟩ := r.remove

  apply isClosed_of_closure_subset
  intro v hv
  have eq (i t) : F i (v,t) = 0 :=
    closure_minimal (s := D.B \ Z) (t := {x : FourPoints | F i (x,t) = 0})
      (fun x h => off i x h.2 t)
      (isClosed_eq ((cf i).comp (continuous_id.prodMk continuous_const)) continuous_const) hv
  have mem : v ∈ D.B := closure_minimal sdiff_subset D.bcompact.isClosed hv
  refine ⟨mem,?_⟩
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := mem
  rw [← D.shifted_zero F] at hz
  exact avoid z (replaceField hz fun i t => (zero_smul _ _).trans
    ((one_smul _ _).trans (eq i t)).symm)

end
end Tame.Ray.Box.ConeTest

end
