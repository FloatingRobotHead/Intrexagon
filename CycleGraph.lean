module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section
namespace WeakSakuma
open Set Function
open scoped Classical
noncomputable section

theorem cycle_graph {D : Type} [Finite D] (r s : D → D)
    (ri : Involutive r) (si : Involutive s) (rn : ∀ x, r x ≠ x) (sn : ∀ x, s x ≠ x) :
    ∃ (L : Type) (_ : Fintype L) (n : L → ℕ) (nz : ∀ l, NeZero (n l))
      (e : ∀ l, Fin (n l) → D),
      (∀ l, Injective (e l)) ∧
      (∀ l m, l ≠ m → Disjoint (range (e l)) (range (e m))) ∧
      (∀ x, ∃ l i, e l i = x ∨ e l i = r x) ∧
      (∀ l i m j, e l i ≠ r (e m j)) ∧
      ∀ l, letI := nz l
           ∀ i, e l (i+1) = s (r (e l i)) := by
  let f := s ∘ r
  have inj : Injective f := si.injective.comp ri.injective
  have back (x) : f (r (f x)) = r x := by simp only [f,comp_apply,ri _,si _]
  have never (n : ℕ) (x : D) : f^[n] x ≠ r x := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      match n with
      | 0 => exact (rn x).symm
      | 1 => exact sn (r x)
      | k+2 =>
        intro h
        rw [iterate_succ_apply',iterate_succ_apply] at h
        exact ih k (by omega) (f x) (inj (h.trans (back x).symm))
  let O := periodicOrbit f
  have per := inj.mem_periodicPts
  let C (x) : Set (Cycle D) := {O x,O (r x)}
  have flip (x) : C (r x) = C x := by simp only [C,ri _,pair_comm (O (r x)) (O x)]
  have step (x) : C (f x) = C x := by
    have h := periodicOrbit_apply_eq (per (r (f x)))
    rw [back] at h
    simp only [C,O,periodicOrbit_apply_eq (per x),h]
  let L := ↥(range C)
  let d (l : L) := l.property.choose
  have hd (l : L) : C (d l) = l.val := l.property.choose_spec
  let n (l) := minimalPeriod f (d l)
  have nz (l) : NeZero (n l) := ⟨(minimalPeriod_pos_of_mem_periodicPts (per _)).ne'⟩
  let e (l) (i : Fin (n l)) := f^[i.val] (d l)
  have tag (l i) : C (e l i) = l.val := by
    suffices h : ∀ k : ℕ, C (f^[k] (d l)) = l.val from h i.val
    intro k
    induction k with
    | zero => exact hd l
    | succ k ih => rw [iterate_succ_apply',step,ih]
  refine ⟨L,Fintype.ofFinite L,n,nz,e,?_,?_,?_,?_,?_⟩
  · exact fun l i j h => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := d l) i.isLt j.isLt).mp h)
  · intro l m ne
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    exact ne (Subtype.ext (by rw [← tag l i,← tag m j,h]))
  · intro x
    let l : L := ⟨C x,x,rfl⟩
    have hit (y) (hy : O (d l) = O y) : ∃ i, e l i = y := by
      have mem : y ∈ O (d l) := hy.symm ▸ self_mem_periodicOrbit (per y)
      obtain ⟨k,h⟩ := (mem_periodicOrbit_iff (per _)).mp mem
      exact ⟨⟨k % n l,Nat.mod_lt _ (NeZero.pos _)⟩,iterate_mod_minimalPeriod_eq.trans h⟩
    have hx : O (d l) ∈ C x := by
      change O (d l) ∈ l.val
      rw [← hd]
      exact mem_insert _ _
    rcases mem_insert_iff.mp hx with h|h
    · obtain ⟨i,hi⟩ := hit _ h
      exact ⟨l,i,.inl hi⟩
    obtain ⟨i,hi⟩ := hit _ (mem_singleton_iff.mp h)
    exact ⟨l,i,.inr hi⟩
  · intro l i m j h
    obtain rfl : l = m := Subtype.ext (by rw [← tag l i,← tag m j,h,flip])
    have hit : r (e l j) ∈ O (e l j) := by
      rw [← h]
      change e l i ∈ periodicOrbit f (f^[j.val] (d l))
      rw [periodicOrbit_apply_iterate_eq (per _) _]
      exact iterate_mem_periodicOrbit (per _) _
    obtain ⟨k,hk⟩ := (mem_periodicOrbit_iff (per _)).mp hit
    exact never k _ hk
  intro l i
  change f^[(i+1).val] (d l) = f (f^[i.val] (d l))
  rw [← iterate_succ_apply' f,Nat.succ_eq_add_one]
  have eq : (i+1).val = (i.val+1) % n l := Nat.add_mod_mod i.val 1 (n l)
  rw [eq]
  exact iterate_mod_minimalPeriod_eq

end
end WeakSakuma
end
