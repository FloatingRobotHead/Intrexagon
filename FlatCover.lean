module
public import FiniteCells
public import Intrexagon.PolyRules
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FiniteHulls (M : Set E) (k : ℕ) : Prop :=
  ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite ∧ s.ncard ≤ k) ∧
    M = ⋃ s ∈ S, convexHull ℝ s

def FlatCover (S : Set E) (n : ℕ) : Prop :=
  ∃ A : Set (AffineSubspace ℝ E), A.Finite ∧
    (∀ a ∈ A, Module.finrank ℝ a.direction ≤ n) ∧ ∀ x ∈ S, ∃ a ∈ A, x ∈ a

theorem FiniteHulls.flat_cover {S : Set E} {n : ℕ} (h : FiniteHulls S (n+1)) :
    FlatCover S n := by
  obtain ⟨A,fin,bound,rfl⟩ := h
  let Z := {s ∈ A | s.Nonempty}
  refine ⟨affineSpan ℝ '' Z,(fin.subset (show Z ⊆ A from fun _ p => p.1)).image _,?_,?_⟩
  · rintro _ ⟨s,⟨hs,ne⟩,rfl⟩
    obtain ⟨f,le⟩ := bound _ hs
    let := f.fintype
    let := ne.to_subtype
    have k := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : s → E)
    rw [Subtype.range_val,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at k
    rw [direction_affineSpan]
    exact Nat.le_of_succ_le_succ (k.trans le)
  intro x hx
  obtain ⟨s,hs,m⟩ := mem_iUnion₂.mp hx
  exact ⟨_,⟨s,⟨hs,convexHull_nonempty_iff.mp ⟨_,m⟩⟩,rfl⟩,convexHull_subset_affineSpan _ m⟩

theorem FlatCover.select_affine [FiniteDimensional ℝ E] {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : X → E} {v : X → Y} {S : Set X} {n : ℕ} (flat : FlatCover (u '' S) n)
    (w : Tame.Poly.Writes S u v) : FlatCover (v '' S) n := by
  obtain ⟨T,fin,dim,cover⟩ := flat
  obtain ⟨A,fa,sel⟩ := w
  let M (a : E →ᵃ[ℝ] Y) (s : AffineSubspace ℝ E) := s.map a
  refine ⟨image2 M A T,fa.image2 M fin,?_,?_⟩
  · rintro _ ⟨a,_,s,hs,rfl⟩
    unfold M
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (dim s hs)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨s,hs,m⟩ := cover _ (mem_image_of_mem u hp)
  obtain ⟨a,ha,e⟩ := sel p hp
  exact ⟨M a s,⟨a,ha,s,hs,rfl⟩,AffineSubspace.mem_map.mpr ⟨u p,m,e.symm⟩⟩

theorem dense_stable {X I : Type} [TopologicalSpace X] [BaireSpace X] [Finite I] {T : I → Set X}
    (closed : ∀ i, IsClosed (T i)) :
    Dense {x | ∀ i, x ∈ T i → T i ∈ 𝓝 x} := by
  have d : Dense (⋂ i, (frontier (T i))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (closed i)))
  refine d.mono fun x hx i h => mem_interior_iff_mem_nhds.mp ?_
  exact by_contra fun n => mem_iInter.mp hx i ⟨subset_closure h,n⟩

theorem FlatCover.rank [FiniteDimensional ℝ E] {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : Set E} {k : ℕ} (poly : FlatCover M k) (x : E)
    (L : U →ₗ[ℝ] E) (inj : Injective L)
    (near : ∀ᶠ y in 𝓝 (0 : U), x + L y ∈ M) : Module.finrank ℝ U ≤ k := by
  obtain ⟨S,fin,bound,cover⟩ := poly
  let := fin.fintype
  let := FiniteDimensional.of_injective L inj
  let f : U →ᵃ[ℝ] E := ⟨fun y => x + L y,L,fun _ _ => by
    simp only [vadd_eq_add,map_add]; abel⟩
  let T := fun s : S => f ⁻¹' (s.val : Set E)
  have closed (s : S) : IsClosed (T s) :=
    s.val.isClosed_of_finiteDimensional.preimage f.continuous_of_finiteDimensional
  obtain ⟨y,hy,good⟩ := (dense_stable closed).inter_nhds_nonempty near
  obtain ⟨s,hs,mem⟩ := cover _ good
  have op := mem_interior_iff_mem_nhds.mpr (hy ⟨s,hs⟩ mem)
  have eq : s.comap f = ⊤ := by
    apply top_unique
    rw [← isOpen_interior.affineSpan_eq_top ⟨_,op⟩]
    exact affineSpan_le.mpr interior_subset
  have dir := AffineSubspace.direction_comap_le f s
  rw [eq,AffineSubspace.direction_top] at dir
  have h := Submodule.finrank_mono (LinearMap.range_le_iff_comap.mpr
    (top_unique dir : s.direction.comap L = ⊤))
  rw [LinearMap.finrank_range_of_inj inj] at h
  exact h.trans (bound _ hs)

end
end WeakSakuma
end
