module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Grid

abbrev Pt (ι : Type) := ι → ℕ

variable {ι : Type} [DecidableEq ι]

def step (i : ι) (p : Pt ι) : Pt ι := Function.update p i (p i + 1)

@[simp] theorem step_self (i : ι) (p : Pt ι) : step i p i = p i + 1 :=
  Function.update_self _ _ _

theorem step_of_ne {i j : ι} (h : j ≠ i) (p : Pt ι) : step i p j = p j :=
  Function.update_of_ne h _ _

theorem step_comm (i j : ι) (p : Pt ι) : step i (step j p) = step j (step i p) := by
  by_cases ij : i = j
  · rw [ij]
  funext k
  by_cases ki : k = i
  · subst k
    rw [step_self,step_of_ne ij,step_of_ne ij,step_self]
  by_cases kj : k = j
  · subst k
    rw [step_of_ne ki,step_self,step_self,step_of_ne ki]
  rw [step_of_ne ki,step_of_ne kj,step_of_ne kj,step_of_ne ki]

open Function

lemma step_update {i j : ι} (ne : j ≠ i) (p : Pt ι) (n : ℕ) :
    step j (update p i n) = update (step j p) i n := by
  funext a
  by_cases ai : a = i
  · subst a
    simp [step, ne.symm]
  by_cases aj : a = j
  · subst a
    simp [step,ne]
  simp [step,ai,aj]

variable [Fintype ι]

def corners (N : ℕ) (S : Finset ι) : Finset (Pt ι) :=
  Fintype.piFinset (fun i => if i ∈ S then Finset.range N else {0})

theorem mem_corners {N : ℕ} {S : Finset ι} {p : Pt ι} :
    p ∈ corners N S ↔ (∀ i ∈ S, p i < N) ∧ (∀ i ∉ S, p i = 0) := by
  rw [corners, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h, k⟩ i
    by_cases hi : i ∈ S
    · simpa [hi] using h i hi
    · simpa [hi] using k i hi

end Tame.Grid

end
