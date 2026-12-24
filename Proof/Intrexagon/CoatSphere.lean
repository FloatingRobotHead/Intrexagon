module

public import Intrexagon.CoatPatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides Brown WeakSakuma
open scoped OnePoint
noncomputable section
variable {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {f : X → ℝ} {h : UnitShell (ℝ × P) → X}
    {u : UnitShell (ℝ × P)} {E : X ≃ₜ (ℝ × P)}

structure StandardFace (h : UnitShell (ℝ × P) → X) : Prop where
  emb : IsEmbedding h
  flat : Flat (range h) P
  patch : ∃ u E, Face h E u ∧ LocalPlane (range h) E (h u)

theorem compactify {A : Type*} [TopologicalSpace A] [CompactSpace A] {g : A × I → X}
    (k : Collar g) : Collar (OnePoint.some ∘ g) := by
  refine ⟨(OnePoint.continuous_coe.comp k.emb.continuous).isClosedEmbedding
    (OnePoint.coe_injective.comp k.emb.injective),?_⟩
  rw [image_comp]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ k.op

theorem StandardFace.thicken (j : StandardFace h) :
    ∃ g : UnitShell (ℝ × P) × I → OnePoint X, Collar g ∧ Patch g ∧
      ∀ y, g (y,mid) = ↑(h y) := by
  have sep := j.flat.separating (isCompact_range j.emb.continuous).isClosed
  obtain ⟨f,s⟩ := sep.global
  obtain ⟨u,E,m,a⟩ := j.patch
  obtain ⟨q,t,v⟩ : ∃ q : X → ℝ, (∀ x, Signed (range h) q x) ∧ Oriented q E (h u) := by
    rcases orient s a with l|l
    · exact ⟨_,s,l⟩
    exact ⟨-f,fun x => (s x).neg,l⟩
  have z := ((t (h u)).1 (mem_range_self u)).1
  obtain ⟨J,p,w⟩ := v.layer z
  obtain ⟨A,B,k,l,r,e⟩ := surround j.flat t j.emb.continuous j.emb.injective rfl J
  exact ⟨_,compactify e,carried k l p w m,fun y => congrArg OnePoint.some (core l r y)⟩

theorem schoenflies (j : StandardFace h)
    (dx : 1 < Module.finrank ℝ X) (dp : 1 < Module.finrank ℝ (ℝ × P)) :
    ∃ H : OnePoint X ≃ₜ OnePoint (ℝ × P), ∀ y : UnitShell (ℝ × P), H ↑(h y) = ↑y.val := by
  have : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨g,k,e,t⟩ := j.thicken
  obtain ⟨H,d⟩ := k.sphere e (double_heights dx) dp
  exact ⟨H,fun y => (congrArg H (t y).symm).trans (d y)⟩

end
end Tame.Coat

end
