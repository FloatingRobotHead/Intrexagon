module
public import Triangulate

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Tower
noncomputable section

structure FlatLoop {X : Type} [TopologicalSpace X] (γ : T → X) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  e : ↥K.points ≃ₜ X
  vertices : ∀ i, ∃ x : ↥K.points, 0 < x.val i
  marked : ∃ W : Set V, ∀ x, e x ∈ range γ ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  mdim : ∀ x, e x ∈ range γ → ({i | x.val i ≠ 0} : Set V).ncard ≤ 2

attribute [instance] FlatLoop.finite

namespace FlatLoop
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)

def star (i : D.V) : Set X := {x | 0 < (D.e.symm x).val i}

theorem in_star_iff (x : X) (i : D.V) :
    x ∈ D.star i ↔ (D.e.symm x).val i ≠ 0 :=
  ⟨fun h => (show 0 < (D.e.symm x).val i from h).ne',
    fun h => lt_of_le_of_ne (D.K.nonneg _ (D.e.symm x).property i) (Ne.symm h)⟩

theorem star_nonempty (i : D.V) : (D.star i).Nonempty := by
  obtain ⟨x,h⟩ := D.vertices i
  exact ⟨D.e x,by change 0 < (D.e.symm (D.e x)).val i; rwa [D.e.symm_apply_apply]⟩

end FlatLoop

abbrev Presentation.Rise.Triangulation.asLoop
    {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation) : FlatLoop H.curve :=
  ⟨D.V,D.K,D.e,D.vertices,D.marked,D.mdim⟩

end
end WeakSakuma
end
