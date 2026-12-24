module
public import HullTests
public import FlatCover

@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem union_tests {M : Set E} {k : ℕ} (m : FiniteHulls M k) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x ∈ M, ∀ y : E, (∀ i, 0 ≤ (p i).eval x → 0 ≤ (p i).eval y) → y ∈ M := by
  classical
  obtain ⟨S,fin,small,rfl⟩ := m
  letI : Fintype S := fin.fintype
  choose J inst p hp using fun s : S => hull_halfspaces s.val (small _ s.property).1
  letI : ∀ s, Fintype (J s) := inst
  refine ⟨Σ s, J s,inferInstance,fun z => p z.1 z.2,?_⟩
  intro x hx y pos
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hx
  let a : S := ⟨s,hs⟩
  exact mem_iUnion₂.mpr ⟨s,hs,(hp a y).mpr (fun j => pos ⟨a,j⟩ ((hp a x).mp h j))⟩

theorem hull_cells {M : Set E} {k : ℕ} (cm : IsCompact M) (m : FiniteHulls M k)
    {K : Type} [Fintype K] (extra : K → AffineTest E) :
    ∃ (J : Type) (_ : Fintype J) (A : FiniteCells E J), A.region = M ∧ ∀ k, extra k ∈ range A.test := by
  obtain ⟨I,_,p,hp⟩ := union_tests m
  exact ⟨I ⊕ K,inferInstance,⟨Sum.elim p extra,M,cm,
    fun x hx y pos _ => hp x hx y (fun i => pos (.inl i))⟩,rfl,fun k => ⟨.inr k,rfl⟩⟩

theorem FiniteCells.mark_hulls {I : Type} [Fintype I] (A : FiniteCells E I)
    {N : Set E} {k : ℕ} (n : FiniteHulls N k) :
    ∃ (J : Type) (_ : Fintype J) (B : FiniteCells E J), B.region = A.region ∧
      (∀ x ∈ N, ∀ y, B.label x ⊆ B.label y → y ∈ N) ∧ range A.test ⊆ range B.test := by
  obtain ⟨L,_,q,hq⟩ := union_tests n
  let B : FiniteCells E (I ⊕ L) := ⟨Sum.elim A.test q,A.region,A.compact,
    fun x hx y p m => A.saturated x hx y (fun i => p (.inl i)) (fun i => m (.inl i))⟩
  refine ⟨_,inferInstance,B,rfl,fun x hx y h => hq x hx y fun i => (B.sub_iff.mp h).1 (.inr i),?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

theorem FiniteCells.parametrization {J X : Type} [Fintype J] [TopologicalSpace X]
    (A : FiniteCells E J) {d : X → E} (ed : Topology.IsEmbedding d) (reg : A.region = range d) :
    ∃ e : ↥A.K.points ≃ₜ X, ∀ x, d (e x) = A.point x.val := by
  let u := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr (A.realize_range.trans reg))
  exact ⟨u.trans ed.toHomeomorph.symm,fun x =>
    congrArg Subtype.val (ed.toHomeomorph.apply_symm_apply (u x))⟩

end
end WeakSakuma
end
