module
public import MarkedTower
public import LiftedMark
public import TerminalBoundary
public import CellDimension

@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial
noncomputable section

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem region_hulls : FiniteHulls (range H.embed) 4 := by
  rw [← image_univ]
  exact H.cell_hulls (fun z _ => P.dim _ (H.r.q z).property) (fun _ _ _ _ _ _ => subset_univ _)

theorem curve_hulls (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (ad : P.Adapted m) : FiniteHulls (H.embed '' range H.curve) 2 := by
  have marked (z) (hz : z ∈ range H.curve) : P.e (H.r.q z) ∈ range (slope F m) := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t,((H.down_disk (diskBoundary t)).trans (h.boundary t)).symm⟩
  exact H.cell_hulls (fun z hz => ad.small _ (marked z hz)) fun z hz _ conn mem sub =>
    H.connected_mark h em conn ⟨z,mem,hz⟩ (fun _ hy => ad.faces _ _ (marked z hz) (sub _ hy))

def supplementary : P.V ⊕ Fin H.n → AffineTest H.Space
  | .inl i => ⟨(LinearMap.proj i).comp (LinearMap.fst ℝ _ _),0⟩
  | .inr j => ⟨(LinearMap.proj j).comp (LinearMap.snd ℝ _ _),1/8⟩

theorem boundary_closed_faces (ad : P.Adapted m) {J : Type} [Fintype J]
    (A : FiniteCells H.Space J) (reg : A.region = range H.embed)
    (extra : ∀ k, H.supplementary k ∈ range A.test) :
    ∀ x ∈ H.embed '' H.interiorSetᶜ, ∀ y, A.label x ⊆ A.label y →
      y ∈ H.embed '' H.interiorSetᶜ := by
  rintro _ ⟨x,hx,rfl⟩ y sub
  obtain ⟨pos,neg⟩ := A.sub_iff.mp sub
  have hy := A.saturated _ (show H.embed x ∈ A.region by rw [reg]; exact mem_range_self x) y pos neg
  rw [reg] at hy
  obtain ⟨z,rfl⟩ := hy
  have le (k) : (H.supplementary k).eval (H.embed x) ≤ 0 →
      (H.supplementary k).eval (H.embed z) ≤ 0 := by
    obtain ⟨j,e⟩ := extra k
    rw [← e]
    exact neg j
  refine ⟨z,H.terminal_boundary_mono ad.links.closedFace x z hx ?_ ?_,rfl⟩
  · intro i eq
    have zero : (H.embed x).1 i - 0 ≤ 0 := (sub_nonpos.mpr eq.le)
    exact (sub_nonpos.mp (le (.inl i) zero)).antisymm (P.K.nonneg _ (H.r.q z).property i)
  · intro j t
    exact sub_nonpos.mp (le (.inr j) (sub_nonpos.mpr t))

structure Triangulation where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  e : ↥K.points ≃ₜ H.B.X
  vertices : ∀ i, ∃ x : ↥K.points, 0 < x.val i
  project_cells : ∃ v : V → R3, ∀ x, P.e (H.r.q (e x)) = ∑ i, x.val i • v i
  dim : ∀ x : ↥K.points, ({i | x.val i ≠ 0} : Set V).ncard ≤ 4
  boundary : ∃ W : Set V, ∀ x, e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  marked : ∃ W : Set V, ∀ x, e x ∈ range H.curve ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  mdim : ∀ x, e x ∈ range H.curve → ({i | x.val i ≠ 0} : Set V).ncard ≤ 2

attribute [instance] Triangulation.finite

end Presentation.Rise
end
end WeakSakuma
end
