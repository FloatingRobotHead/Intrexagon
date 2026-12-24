module

public import Intrexagon.BrownMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {a b : Y}
variable [CompactSpace X] [T2Space X] [T2Space Y] {U V : Set Y}

omit [T2Space Y] in
def Squeeze (a b : Y) (U : Set Y) : Prop :=
  ∀ D ∈ 𝓝 a, ∃ H : Y ≃ₜ Y, (∀ᶠ y in 𝓝 a, H y = y) ∧
    (∀ᶠ y in 𝓝 b, H y = y) ∧ MapsTo H U D

structure Half (q f : X → Y) (a : Y) (U : Set Y) : Prop where
  cont : Continuous q
  onto : Surjective q
  single : ∀ z, z ≠ a → Simple q z
  fixes : ∀ y ∈ U, ∀ x, q x = y ↔ f x = y

theorem DoubleMap.half (d : DoubleMap f a b) {q : X → Y}
    (u : Resolved q f a) (s : Squeeze a b U) : ∃ Q, Half Q f a U := by
  obtain ⟨H,g,h,n⟩ := s _ u.near
  obtain ⟨L,e⟩ := d.lift H g h
  refine ⟨H.symm ∘ q ∘ L,⟨H.symm.continuous.comp (u.cont.comp L.continuous),
    H.symm.surjective.comp (u.onto.comp L.surjective),?_,?_⟩⟩
  · intro z ne x y i j
    exact L.injective (u.single (H z) (fun w => ne (H.injective (w.trans g.self_of_nhds.symm)))
      _ _ (H.symm_apply_eq.mp i) (H.symm_apply_eq.mp j))
  intro y m x
  change H.symm (q (L x)) = y ↔ f x = y
  rw [H.symm_apply_eq,n m (L x),e,H.injective.eq_iff]

omit [T2Space X] in
theorem sew {A B : X → Y} (l : Half A f a U) (r : Half B f b V)
    (c : Continuous f) (k : IsClosed U) (j : IsClosed V)
    (e : U ∪ V = univ) (na : a ∉ V) (nb : b ∉ U) :
    ∃ H : X ≃ₜ Y, ∀ x, f x ∈ U ∩ V → H x = f x := by
  classical
  let G (x) := if f x ∈ U then B x else A x
  have i (x) (m : f x ∈ U) : G x = B x := ite_eq_left m
  have w (x) (m : f x ∈ V) : G x = A x := by
    by_cases t : f x ∈ U
    · rw [i x t,(r.fixes _ m x).mpr rfl,(l.fixes _ t x).mpr rfl]
    exact ite_eq_right t
  have cg : Continuous G := by
    have eq : f ⁻¹' U ∪ f ⁻¹' V = univ := by rw [← preimage_union,e,preimage_univ]
    rw [← continuousOn_univ,← eq]
    exact (r.cont.continuousOn.congr fun _ m => i _ m).union_of_isClosed
      (l.cont.continuousOn.congr fun _ m => w _ m) (k.preimage c) (j.preimage c)

  have fiber {U V : Set Y} {a b : Y} {A B : X → Y} (l : Half A f a U) (r : Half B f b V)
      (cover : U ∪ V = univ) (outside : b ∉ U)
      (i : ∀ x, f x ∈ U → G x = B x) (w : ∀ x, f x ∈ V → G x = A x)
      (z : Y) (m : z ∈ U) : ∃! x, G x = z := by
    have eq (x) : G x = z ↔ B x = z := by
      by_cases t : f x ∈ U
      · rw [i x t]
      have u := (show f x ∈ U ∪ V by rw [cover]; trivial).resolve_left t
      rw [w x u,l.fixes _ m x,(r.fixes _ u x).mpr rfl]
    simp only [eq]
    obtain ⟨x,h⟩ := r.onto z
    exact ⟨x,h,fun y e => r.single _ (fun g => outside (g ▸ m)) _ _ e h⟩
  have bij : Bijective G := by
    apply (bijective_iff_existsUnique _).mpr
    intro z
    exact (show z ∈ U ∪ V by rw [e]; trivial).elim
      (fiber l r e nb i w z) (fiber r l ((union_comm _ _).trans e) na w i z)
  have cc : Continuous (Equiv.ofBijective G bij) := cg
  exact ⟨cc.homeoOfEquivCompactToT2,fun x m => (i x m.1).trans ((r.fixes _ m.2 x).mpr rfl)⟩

end
end Tame.Brown

end
