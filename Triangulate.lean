module
public import CommonCells
public import TerminalCells
public import VertexStars

@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial
noncomputable section

theorem FiniteCells.vertex_used {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type} [Fintype J] (A : FiniteCells E J) (i : A.V) :
    ∃ x : ↥A.K.points, 0 < x.val i := by
  classical
  exact ⟨⟨_,A.vertex_coords i⟩,show 0 < Tower.Complex.vertex i i by simp [Tower.Complex.vertex]⟩

theorem FiniteCells.marked_curve {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Type} [Fintype J]
    (A : FiniteCells E J) {f : X → E} (emb : IsEmbedding f) (reg : A.region = range f)
    {γ : T → X} (gn : FiniteHulls (f '' range γ) 2)
    (mark : ∀ x ∈ f '' range γ, ∀ y, A.label x ⊆ A.label y → y ∈ f '' range γ) :
    ∃ e : ↥A.K.points ≃ₜ X, (∀ x, f (e x) = A.point x.val) ∧
      (∃ W : Set A.V, ∀ x, e x ∈ range γ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) ∧
      ∀ x, e x ∈ range γ → ({i | x.val i ≠ 0} : Set A.V).ncard ≤ 2 := by
  obtain ⟨e,eq⟩ := A.parametrization emb reg
  have mem (x : ↥A.K.points) : e x ∈ range γ ↔ A.point x.val ∈ f '' range γ := by
    rw [← eq]
    exact (emb.injective.mem_set_image).symm
  exact ⟨e,eq,⟨{i | A.center i ∈ f '' range γ},fun x =>
    (mem x).trans (A.point_marked_iff mark x.property)⟩,
    fun x hx => A.cover_dim gn.flat_cover mark x.property ((mem x).mp hx)⟩

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem triangulate (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m) :
    Nonempty H.Triangulation := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : CompactSpace H.B.X := H.last.full.compact
  have gm := H.region_hulls
  have gn := H.curve_hulls h em ad
  obtain ⟨I,_,B,r,tests⟩ := hull_cells (isCompact_range H.embed_closed.continuous) gm H.supplementary
  obtain ⟨J,inst,A,reg,mark,extra⟩ := B.mark_hulls gn
  replace reg := reg.trans r
  have face := H.boundary_closed_faces ad A reg (fun k => extra (tests k))
  obtain ⟨e,eq,curve,dim⟩ := A.marked_curve H.embed_closed.isEmbedding reg gn mark
  have mem (x : ↥A.K.points) (S : Set H.B.X) :
      e x ∈ S ↔ A.point x.val ∈ H.embed '' S := by
    rw [← eq]
    exact (H.embed_closed.injective.mem_set_image).symm
  have total : FiniteHulls A.region 4 := by rw [reg]; exact gm
  refine ⟨⟨A.V,A.K,e,A.vertex_used,?_,fun x => A.flat_dim total.flat_cover _ x.property,
    ⟨{i | A.center i ∈ H.embed '' H.interiorSetᶜ},
      fun x => (mem x _).trans (A.point_marked_iff face x.property)⟩,curve,dim⟩⟩
  obtain ⟨v,hv⟩ := ad.affine
  let L : H.Space →ₗ[ℝ] R3 :=
    (∑ i, (LinearMap.proj i : (P.V → ℝ) →ₗ[ℝ] ℝ).smulRight (v i)).comp (LinearMap.fst ℝ _ _)
  have proj (x : H.B.X) : L (H.embed x) = P.e (H.r.q x) := by
    simp only [L,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.sum_apply,
      LinearMap.smulRight_apply,LinearMap.proj_apply]
    exact (hv _).symm
  refine ⟨L ∘ A.center, fun x => ?_⟩
  rw [← proj,eq]
  simp only [FiniteCells.point,map_sum,map_smul,comp_apply]

variable {H}

def Triangulation.star (D : H.Triangulation) (i : D.V) : Set H.B.X :=
  {x | 0 < (D.e.symm x).val i}

open scoped Classical in
def Triangulation.tip (D : H.Triangulation) (v : D.V) : ↥D.K.points :=
  ⟨_,D.K.vertex_mem (D.vertices v).choose.property (D.vertices v).choose_spec.ne'⟩

theorem Triangulation.star_exact (D : H.Triangulation) : Terminal.CoversExact D.star := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : ConnectedSpace H.B.X := H.last.connected H.cg
  exact D.K.star_cover D.e H.last.terminal

end Presentation.Rise
end
end WeakSakuma
end
