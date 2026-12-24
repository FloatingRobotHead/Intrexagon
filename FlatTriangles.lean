module
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import FlatTools
public import SimplexHulls
public import TriangleMap

@[expose] public section
namespace WeakSakuma
open Set
noncomputable section

theorem affine_hulls {V : Type} [Fintype V] {K : Tower.Complex V} (v : V → R3) (k : ℕ) :
    ∃ S, FiniteHulls S k ∧ ∀ z : ↥K.points, ({i | z.val i ≠ 0} : Set V).ncard ≤ k →
      Position.affine v z ∈ S := by
  classical
  let A := {s : Set V | s.ncard ≤ k}
  refine ⟨⋃ s ∈ A, convexHull ℝ (v '' s),finite_hulls (s := fun s => v '' s) (toFinite A)
    (fun s hs => ⟨toFinite _,(ncard_image_le (toFinite _)).trans hs⟩) rfl,?_⟩
  intro z dim
  let s : Set V := {i | z.val i ≠ 0}
  refine mem_iUnion₂.mpr ⟨s,dim,?_⟩
  have van i (_ : i ∈ Finset.univ) (hi : i ∉ s.toFinset) : z.val i = 0 :=
    by simpa [s] using hi
  rw [Position.affine, ← Finset.sum_subset (Finset.subset_univ s.toFinset)
    (fun i a b => by rw [van i a b,zero_smul])]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => K.nonneg _ z.property i)
    ((Finset.sum_subset (Finset.subset_univ _) van).trans (K.total _ z.property))
    (fun i hi => subset_convexHull ℝ _ (mem_image_of_mem _ (mem_toFinset.mp hi)))

theorem affine_planes {V X : Type} [Fintype V] {K : Tower.Complex V}
    (v : V → R3) (c : X → ↥K.points) {f : X → R3}
    (lin : ∀ z, f z = Position.affine v (c z))
    (dim : ∀ z, ({i | (c z).val i ≠ 0} : Set V).ncard ≤ 3) : FlatCover (range f) 2 := by
  obtain ⟨S,h,inc⟩ := affine_hulls (K := K) v 3
  apply h.flat_cover.mono
  rintro _ ⟨z,rfl⟩
  rw [lin]
  exact inc _ (dim z)

end
end WeakSakuma
end
