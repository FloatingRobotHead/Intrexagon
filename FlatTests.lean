module
public import TerminalCells

@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem one_flat (a : AffineSubspace ℝ E) :
    ∃ (J : Type) (_ : Fintype J) (t : J → AffineTest E),
      ∀ x, x ∈ a ↔ ∀ j, (t j).eval x = 0 := by
  by_cases h : ∃ x, x ∈ a
  · obtain ⟨y,hy⟩ := h
    let b := Module.finBasis ℝ (E ⧸ a.direction)
    let q := a.direction.mkQ
    refine ⟨Fin (Module.finrank ℝ (E ⧸ a.direction)),inferInstance,
      fun i => ⟨(b.coord i).comp q,b.coord i (q y)⟩,?_⟩
    intro x
    have eq : x ∈ a ↔ q x = q y := by
      rw [show q x = q y ↔ x-y ∈ a.direction from Submodule.Quotient.eq a.direction]
      simpa using AffineSubspace.vadd_mem_iff_mem_direction (x-y) hy
    rw [eq]
    constructor
    · intro e i
      exact sub_eq_zero.mpr (congrArg (b.coord i) e)
    · intro e
      exact b.ext_elem fun i => sub_eq_zero.mp (e i)
  refine ⟨Unit,inferInstance,fun _ => ⟨0,1⟩,fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,?_⟩⟩
  intro e
  have bad : (0:ℝ) - 1 = 0 := e ()
  norm_num at bad

theorem flat_tests {P L : Set (AffineSubspace ℝ E)} (p : P.Finite) (l : L.Finite) :
    ∃ (J : Type) (_ : Fintype J) (test : J → AffineTest E),
      ∀ a ∈ P ∪ L, ∃ S : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ S, (test j).eval x = 0 := by
  letI := (p.union l).fintype
  choose I inst t eq using fun a : ↥(P ∪ L) => one_flat a.val
  letI : ∀ a, Fintype (I a) := inst
  refine ⟨Σ a, I a,inferInstance,fun j => t j.1 j.2,?_⟩
  intro a ha
  let b : ↥(P ∪ L) := ⟨a,ha⟩
  refine ⟨range (fun j => (⟨b,j⟩ : Σ c, I c)),?_⟩
  intro x
  rw [show x ∈ a ↔ _ from eq b x]
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact h i
  exact fun h i => h _ (mem_range_self i)

end
end WeakSakuma
end
