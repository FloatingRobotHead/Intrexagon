module

public import ConeTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot}

theorem replaceField {B : ConeTest K} {z : TestPoint B.τ} {F G : Field} {a b : ℝ}
    (h : z ∈ B.shifted F a)
    (eq : ∀ i r, a • F i (vertices K B.w z.1,r) = b • G i (vertices K B.w z.1,r)) :
    z ∈ B.shifted G b := by
  simpa only [shifted,contactSet,mem_ofPred_eq,moved,eq] using h

@[simp] theorem shifted_zero (D : ConeTest K) (F : Field) : D.shifted F 0 = D.S := by
  simp only [shifted,contactSet,moved,zero_smul,sub_zero,S,RawTest]

structure Chart (D R : ConeTest K) where
  f : TestPoint D.τ → TestPoint R.τ
  cf : Continuous f
  moved : ∀ {F z a}, z ∈ D.shifted F a →
    f z ∈ R.shifted F a ∧ vertices K R.w (f z).1 = vertices K D.w z.1

theorem Chart.original {D R : ConeTest K} (c : Chart D R)
    {z : TestPoint D.τ} (h : z ∈ D.S) :
    c.f z ∈ R.S ∧ vertices K R.w (c.f z).1 = vertices K D.w z.1 := by
  rw [← D.shifted_zero 0] at h
  rw [← R.shifted_zero 0]
  exact c.moved h

theorem Chart.base_subset {D R : ConeTest K} (chart : Chart D R) : D.B ⊆ R.B := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨hit,eq⟩ := chart.original hz
  exact ⟨_,⟨_,hit,rfl⟩,eq⟩

end
end Tame.Ray.Box.ConeTest

end
