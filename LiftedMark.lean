module
public import MarkConnected
public import FlatCover

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial StarGraph
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_hulls {ι : Type} {s : ι → Set E} {C : Set ι} {k : ℕ} {M : Set E}
    (f : C.Finite) (b : ∀ i ∈ C, (s i).Finite ∧ (s i).ncard ≤ k)
    (e : M = ⋃ i ∈ C, convexHull ℝ (s i)) : FiniteHulls M k := by
  refine ⟨s '' C,f.image s,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact b i hi
  rw [e,biUnion_image]

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

abbrev Space := (P.V → ℝ) × (Fin H.n → ℝ)
abbrev embed : H.B.X → H.Space := H.L.coordinates H.r

theorem embed_closed : IsClosedEmbedding H.embed :=
  H.L.coordinates_embedding H.last.full H.last.tracks H.r (by norm_num) P.dim

theorem cell_hulls {Z : Set H.B.X} {k : ℕ}
    (dim : ∀ z ∈ Z, ({v | (H.r.q z).val v ≠ 0} : Set P.V).ncard ≤ k)
    (whole : ∀ z ∈ Z, ∀ S, IsPreconnected S → z ∈ S →
      (∀ y ∈ S, ∀ v, (H.r.q z).val v = 0 → (H.r.q y).val v = 0) → S ⊆ Z) :
    FiniteHulls (H.embed '' Z) k := by
  classical
  have small : (1/8:ℝ) < 1/4 := by norm_num
  let F := H.L.linearCopy H.B
  let verts (p : Fin H.n × Set P.V) := (F p.1 ∘ corner (H.L.v p.1) (1/8)) '' p.2
  let C := {p : Fin H.n × Set P.V | p.2.ncard ≤ k ∧ convexHull ℝ (verts p) ⊆ H.embed '' Z}
  refine finite_hulls (C := C) (s := verts) (toFinite C)
    (fun p hp => ⟨(toFinite _).image _,(ncard_image_le (toFinite _)).trans hp.1⟩) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩ := H.L.piece_cover H.last.full z
    let x := H.r.q z
    let s := {v | x.val v ≠ 0}
    let U := truncated (H.L.v j) (1/8) s
    have eq : convexHull ℝ (verts (j,s)) = F j '' U := by
      rw [show U = _ from truncated_hull _ _ _ H.L.pos.le (by norm_num)
        (show H.L.v j ∈ s from (H.L.piece_sub H.r j hj).1.ne'),
        LinearMap.image_convexHull,image_image]
      rfl
    have mem : H.embed z ∈ F j '' U :=
      ⟨x.val,⟨P.K.nonneg _ x.property,P.K.total _ x.property,fun _ h => not_not.mp h,
        H.L.projected H.r hj⟩,(H.L.linear_on_piece H.last.tracks H.r small P.dim hj).symm⟩
    refine mem_iUnion₂.mpr ⟨(j,s),⟨dim z hz,?_⟩,eq.symm ▸ mem⟩
    rw [eq]
    have sub : F j '' U ⊆ range H.embed := by
      rintro _ ⟨u,⟨un,ut,us,uv⟩,rfl⟩
      have hu := P.K.face _ x.property u un ut (fun v hv => us v (fun h => h hv))
      have patch : (⟨u,hu⟩ : P.K.points) ∈ H.L.patch j := uv
      rw [← H.L.piece_target H.r j] at patch
      obtain ⟨q,hq,e⟩ := patch
      exact ⟨q,(H.L.linear_on_piece H.last.tracks H.r small P.dim hq).trans
        (congrArg (F j) (congrArg Subtype.val e))⟩
    let S := H.embed ⁻¹' (F j '' U)
    have im : H.embed '' S = F j '' U := image_preimage_eq_of_subset sub
    have conn : IsPreconnected S := H.embed_closed.isEmbedding.isInducing.isPreconnected_image.mp
      (by rw [im]; exact ((convex_truncated _ _ _).linear_image (F j)).isPreconnected)
    rw [← im]
    apply image_mono (whole z hz S conn mem ?_)
    rintro y ⟨u,hu,e⟩ v hv
    have e' : u = (H.r.q y).val := congrArg Prod.fst e
    rw [← e']
    exact hu.2.2.1 v (fun n => n hv)
  intro y hy
  obtain ⟨p,hp,e⟩ := mem_iUnion₂.mp hy
  exact hp.2 e

end Presentation.Rise
end
end WeakSakuma
end
