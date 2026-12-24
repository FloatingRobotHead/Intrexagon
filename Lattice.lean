module

public import FourLevels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Real Filter Topology
noncomputable section

variable (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
include A kn

theorem twelve_sticks {n : ℕ} (p q : Fin n → Space)
    (cov : range K.curve = ⋃ i, segment ℝ (p i) (q i)) (H : Fin 3 → Form)
    (nz : ∀ i, H i ≠ 0)
    (axes : ∀ j i k, H i (p j) ≠ H i (q j) → H k (p j) ≠ H k (q j) → i = k) :
    12 ≤ n := by
  classical
  have pick (i : Fin 3) : ∃ f : Fin 4 → Fin n, Function.Injective f ∧
      ∀ k, H i (p (f k)) ≠ H i (q (f k)) := by
    obtain ⟨s,out,h⟩ := four_avoiding A K kn (H i) (nz i) (range (H i ∘ p)) (finite_range _)
    obtain ⟨x,hx,inj⟩ := (le_encard_iff_exists_fin_injective _ 4).mp (by simpa using h :
      (↑(4:ℕ) : ENat) ≤ (range K.curve ∩ {a | H i a = s}).encard)
    have mem (k) : ∃ j t, edge (p j) (q j) t = x k := by
      obtain ⟨j,a,b,_,_,e,eq⟩ := mem_iUnion.mp (cov ▸ (hx k).1 : x k ∈ ⋃ j, segment ℝ (p j) (q j))
      exact ⟨j,b,by rw [edge,show 1-b=a by linarith,eq]⟩
    choose f t ht using mem
    have eq (k) : H i (p (f k)) - s + t k * (H i (q (f k)) - H i (p (f k))) = 0 := by
      have e := edgeH (H i) s (p (f k)) (q (f k)) (t k)
      rw [ht,show H i (x k) = s from (hx k).2] at e
      linarith
    have ne (k) : H i (p (f k)) ≠ H i (q (f k)) := by
      intro e
      have z := eq k
      rw [← e,sub_self,mul_zero,add_zero] at z
      exact out ⟨f k,sub_eq_zero.mp z⟩
    refine ⟨f,?_,ne⟩
    intro k l e
    apply inj
    have z := eq k
    rw [e] at z
    have same : t k = t l := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (ne l).symm)
      linarith [eq l]
    rw [← ht,← ht,e,same]
  choose f inj ne using pick
  have unique : Function.Injective (fun v : Fin 3 × Fin 4 => f v.1 v.2) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    change f i k = f j l at e
    have h := axes (f i k) i j (ne i k) (by rw [e]; exact ne j l)
    subst j
    rw [inj i e]
  simpa using Fintype.card_le_of_injective _ unique

theorem cubic_sticks {n : ℕ} (p q : Fin n → Space)
    (cov : range K.curve = ⋃ i, segment ℝ (p i) (q i))
    (axes : ∀ j i k, p j i ≠ q j i → p j k ≠ q j k → i = k) : 12 ≤ n := by
  refine twelve_sticks A K kn p q cov (fun i => EuclideanSpace.projₗ i) ?_ axes
  intro i eq
  have z := LinearMap.congr_fun eq (EuclideanSpace.single i 1)
  simp at z

end
end Tame

end
