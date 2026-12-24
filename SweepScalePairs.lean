module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import RatioSlice
public import Mathlib.Topology.Sequences

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Set Topology

theorem repeated_label {α : Type*} [Countable α] [Nonempty α] (good : α → ℕ → Prop)
    (cover : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ a, ∃ᶠ n in atTop, good a (φ n))
    : ∃ a, ∃ᶠ g : ℕ in atTop, ∃ i : ℕ → ℕ, StrictMono i ∧
      ∀ n, good a (i n) ∧ good a (i n + g) := by
  classical
  obtain ⟨f,onto⟩ := exists_surjective_nat α
  have finite : ∃ M : ℕ, ∀ᶠ n in atTop, ∃ j ≤ M, good (f j) n := by
    by_contra! fail
    obtain ⟨φ,m,no⟩ := extraction_forall_of_frequently fail
    obtain ⟨a,h⟩ := cover φ m
    obtain ⟨j,rfl⟩ := onto a
    obtain ⟨n,hn,le⟩ := (h.and_eventually (eventually_ge_atTop j)).exists
    exact no n j le hn
  obtain ⟨M,h⟩ := finite
  have often : ∃ᶠ g : ℕ in atTop, ∃ a : Fin (M+1), ∃ i : ℕ → ℕ, StrictMono i ∧
      ∀ n, good (f a) (i n) ∧ good (f a) (i n + g) := by
    refine frequently_atTop.mpr fun J => ?_
    have blocks : ∃ᶠ n in atTop, ∃ b : Fin (M+2) → Fin (M+1),
        ∀ p, good (f (b p)) (n+p.val*J) := by
      obtain ⟨N,t⟩ := eventually_atTop.mp h
      apply Eventually.frequently
      filter_upwards [eventually_ge_atTop N] with n hn
      refine Classical.axiomOfChoice (r := fun (p : Fin (M+2)) (j : Fin (M+1)) =>
        good (f j) (n+p.val*J)) ?_
      intro p
      obtain ⟨j,hj,ok⟩ := t (n+p.val*J) (hn.trans (Nat.le_add_right _ _))
      exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,ok⟩
    obtain ⟨b,recur⟩ := frequently_exists.mp blocks
    obtain ⟨p,q,lt,e⟩ : ∃ p q, p < q ∧ b p = b q := by
      obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
      rcases ne.lt_or_gt with t|t
      · exact ⟨u,v,t,same⟩
      exact ⟨v,u,t,same.symm⟩
    obtain ⟨φ,mono,hit⟩ := extraction_of_frequently_atTop recur
    refine ⟨(q.val-p.val)*J, Nat.le_mul_of_pos_left J (Nat.sub_pos_of_lt lt), b p,
      fun n => φ n + p.val*J,fun _ _ l => Nat.add_lt_add_right (mono l) _,fun n => ⟨hit n p,?_⟩⟩
    rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le lt.le,e]
    exact hit n q
  obtain ⟨a,ha⟩ := frequently_exists.mp often
  exact ⟨f a,ha⟩

theorem ratio_bounds {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {g : ℕ}
    (far : C < 2^g * c) {μ ν q r : ℝ} (pos : 0 < μ) (eq : ν = μ / 2^g)
    (a : c * μ < r) (b : r < C * μ) (u : c * ν < q) (v : q < C * ν) :
    0 < r ∧ (c / 2^g) / C < q / r ∧ q / r < 1 := by
  have pr := (mul_pos hc pos).trans a
  have move (t : ℝ) : t * ν = (t / 2^g) * μ := by rw [eq]; ring
  rw [move] at u v
  refine ⟨pr,(lt_div_iff₀ pr).mpr ?_,(div_lt_one pr).mpr ?_⟩
  · calc
      _ < (c / 2^g / C) * (C * μ) := mul_lt_mul_of_pos_left b (by positivity)
      _ = (c / 2^g) * μ := by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
      _ < _ := u
  exact v.trans (((mul_lt_mul_of_pos_right ((div_lt_iff₀' (by positivity)).mpr far) pos)).trans a)

end Tame.Triangle

end
