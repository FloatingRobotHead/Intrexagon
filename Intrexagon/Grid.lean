module

public import Tame.Stability
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Filter Topology Set
noncomputable section
variable {K : Knot} {n : ℕ}

def GridWitness (K : Knot) (n : ℕ) : Prop :=
  ∃ j : Fin 6 → Fin n, StrictMono j ∧
    TrefoilHexagon (fun i => K.curve ((j i).val / (n : ℝ)))

theorem GridWitness.inscribed (h : GridWitness K n) : HasTrefoilHexagon K := by
  obtain ⟨j,s,t⟩ := h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (j 0).pos
  refine ⟨fun i => (j i).val / (n : ℝ),?_,?_,t⟩
  · intro i k hik
    apply (div_lt_div_iff_of_pos_right hn).mpr
    exact_mod_cast Fin.lt_def.mp (s hik)
  · intro i
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_lt_one hn).mpr (by exact_mod_cast (j i).isLt)⟩

theorem grids_of_stable {P : (Fin 6 → Space) → Prop} {t : Fin 6 → ℝ}
    (s : StrictMono t) (mem : ∀ i, t i ∈ Ico 0 1)
    (stable : ∀ᶠ v in 𝓝 (K.curve ∘ t), P v) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin 6 → Fin n, StrictMono j ∧
      P (fun i => K.curve ((j i).val / (n : ℝ))) := by
  let k (n : ℕ) (i : Fin 6) := ⌊t i * (n : ℝ)⌋₊
  let u (n : ℕ) (i : Fin 6) : ℝ := k n i / (n : ℝ)
  have cv (i) : Tendsto (fun n => u n i) atTop (𝓝 (t i)) :=
    (tendsto_nat_floor_mul_div_atTop (mem i).1).comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n => K.curve ∘ u n) atTop (𝓝 (K.curve ∘ t)) :=
    tendsto_pi_nhds.mpr fun i => (K.continuous.tendsto _).comp (cv i)
  have ord : ∀ᶠ n : ℕ in atTop, StrictMono (u n) := by
    simp only [Fin.strictMono_iff_lt_succ]
    exact eventually_all.mpr fun i =>
      (cv i.castSucc).eventually_lt (cv i.succ) (s Fin.castSucc_lt_succ)
  filter_upwards [eventually_gt_atTop (0 : ℕ),ord,lim.eventually stable] with n hn so hit
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have ok (i) : k n i < n :=
    (Nat.floor_lt (mul_nonneg (mem i).1 pn.le)).mpr (by simpa using mul_lt_mul_of_pos_right (mem i).2 pn)
  refine ⟨fun i => ⟨k n i,ok i⟩,?_,hit⟩
  intro i j ij
  apply Fin.lt_def.mpr
  change k n i < k n j
  exact_mod_cast ((div_lt_div_iff_of_pos_right pn).mp (so ij))

theorem HasTrefoilHexagon.grids (h : HasTrefoilHexagon K) :
    ∀ᶠ n : ℕ in atTop, GridWitness K n := by
  obtain ⟨t,s,mem,tre⟩ := h
  exact grids_of_stable s mem tre.stable

theorem HasTrefoilHexagon.dyadic (h : HasTrefoilHexagon K) :
    ∀ᶠ m : ℕ in atTop, GridWitness K (2^m) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually h.grids

end
end Tame

end
