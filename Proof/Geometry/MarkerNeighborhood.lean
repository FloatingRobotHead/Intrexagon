module

public import MarkerOrder
public import Tame.KnotRay

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology

def FiveOrder (p : Fin 5 → ℝ) : Prop :=
  (StrictMono p ∧ p 4 < p 0 + 1) ∨ (StrictAnti p ∧ p 0 < p 4 + 1)

theorem FiveOrder.forward {a b c d e : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (span : e < a + 1) :
    FiveOrder ![a,b,c,d,e] := by
  refine .inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,span⟩
  intro i
  fin_cases i <;> assumption

theorem FiveOrder.backward {a b c d e : ℝ}
    (ba : b < a) (cb : c < b) (dc : d < c) (ed : e < d) (span : a < e + 1) :
    FiveOrder ![a,b,c,d,e] := by
  refine .inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,span⟩
  intro i
  fin_cases i <;> assumption

variable {p : Fin 5 → ℝ}

def InOrder (rev : Bool) (p : Fin 5 → ℝ) : Prop :=
  if rev then StrictAnti p ∧ p 0 < p 4 + 1 else StrictMono p ∧ p 4 < p 0 + 1

theorem InOrder.five {rev : Bool} (h : InOrder rev p) : FiveOrder p := by
  cases rev
  · exact Or.inl h
  exact Or.inr h

theorem InOrder.stable {rev : Bool} (h : InOrder rev p) : ∀ᶠ q in 𝓝 p, InOrder rev q := by
  have keep : ∀ᶠ q in 𝓝 p, ∀ i j, p i < p j → q i < q j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases lt : p i < p j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt lt).mono fun _ hl _ => hl
    exact Eventually.of_forall fun _ hl => (lt hl).elim
  have width {i j : Fin 5} (lt : p i < p j + 1) : ∀ᶠ q in 𝓝 p, q i < q j + 1 :=
    (continuous_apply i).continuousAt.eventually_lt
      ((continuous_apply j).add continuous_const).continuousAt lt
  cases rev
  · filter_upwards [keep,width h.2] with q hq hw
    exact ⟨fun _ _ ij => hq _ _ (h.1 ij),hw⟩
  · filter_upwards [keep,width h.2] with q hq hw
    exact ⟨fun _ _ ij => hq _ _ (h.1 ij),hw⟩

theorem FiveOrder.stable (h : FiveOrder p) : ∀ᶠ q in 𝓝 p, FiveOrder q := by
  rcases h with inc | dec
  · exact (InOrder.stable (rev := false) inc).mono fun _ h => h.five
  exact (InOrder.stable (rev := true) dec).mono fun _ h => h.five

theorem FiveOrder.pair (h : FiveOrder p) {i j : Fin 5} (ij : i < j) :
    p i < p j ∧ p j < p i + 1 ∨ p j < p i ∧ p i < p j + 1 := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · exact Or.inl ⟨inc ij,(inc.monotone (show j ≤ 4 by omega)).trans_lt
      (span.trans_le (add_le_add_left (inc.monotone (Fin.zero_le i)) 1))⟩
  · exact Or.inr ⟨dec ij,(dec.antitone (Fin.zero_le i)).trans_lt
      (span.trans_le (add_le_add_left (dec.antitone (show j ≤ 4 by omega)) 1))⟩

theorem FiveOrder.injective (h : FiveOrder p) (K : Knot) : Function.Injective (K.curve ∘ p) := by
  have sep (i j : Fin 5) (ij : i < j) : K.curve (p i) ≠ K.curve (p j) := by
    rcases h.pair ij with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact Ray.knot_distinct K lo hi
    exact (Ray.knot_distinct K lo hi).symm
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun gt => sep j i gt eq.symm))
    (le_of_not_gt (fun lt => sep i j lt eq))

theorem FiveOrder.marked {m : ℝ} (h : FiveOrder p) (insertion : m ∈ uIoo (p 1) (p 2)) :
    MarkerOrder (p 0) (p 1) m (p 2) (p 3) (p 4) := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · rw [uIoo_of_lt (inc (by decide : (1 : Fin 5) < 2))] at insertion
    exact Or.inl ⟨inc (by decide),insertion.1,insertion.2,inc (by decide),inc (by decide),span⟩
  · rw [uIoo_of_gt (dec (by decide : (1 : Fin 5) < 2))] at insertion
    exact Or.inr ⟨dec (by decide),dec (by decide),insertion.1,insertion.2,dec (by decide),span⟩

theorem FiveOrder.before {m : ℝ} (h : FiveOrder p) (insertion : m ∈ uIoo (p 0) (p 1)) :
    MarkerOrder (p 0) m (p 1) (p 2) (p 3) (p 4) := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · rw [uIoo_of_lt (inc (by decide : (0 : Fin 5) < 1))] at insertion
    exact Or.inl ⟨insertion.1,insertion.2,inc (by decide),inc (by decide),inc (by decide),span⟩
  · rw [uIoo_of_gt (dec (by decide : (0 : Fin 5) < 1))] at insertion
    exact Or.inr ⟨dec (by decide),dec (by decide),dec (by decide),insertion.1,insertion.2,span⟩

end Tame.Triangle

end
