module

public import PentagonLimit
public import MarkerNeighborhood

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
noncomputable section

def fiveIdx (rev : Bool) : Fin 5 → Fin 6 :=
  if rev then ![0,5,4,3,2] else ![0,2,3,4,5]

def fiveTimes (t : Fin 6 → ℝ) (rev : Bool) : Fin 5 → ℝ :=
  fun j => t (fiveIdx rev j) + if rev ∧ j = 0 then 1 else 0

theorem curve_fiveTimes (K : Knot) (t : Fin 6 → ℝ) (rev : Bool) (j : Fin 5) :
    K.curve (fiveTimes t rev j) = K.curve (t (fiveIdx rev j)) := by
  unfold fiveTimes
  split
  · exact K.periodic _
  · rw [add_zero]

theorem fiveTimes_continuous (rev : Bool) : Continuous (fun t => fiveTimes t rev) :=
  continuous_pi fun j => (continuous_apply (fiveIdx rev j)).add continuous_const

theorem ScaleArray.clock_order {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    {m n k : ℕ} (z : (A.test m n k).S) :
    let t := A.clock6 z
    t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1 := by
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono (A.clock6 z) := fit.order
  exact ⟨ord (by decide),ord (by decide),ord (by decide),ord (by decide),fit.width⟩

theorem fiveTimes_order {t : Fin 6 → ℝ}
    (ord : t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1) (rev : Bool) :
    Triangle.InOrder rev (fiveTimes t rev) := by
  obtain ⟨h₀,h₂,h₃,h₄,h₅⟩ := ord
  cases rev
  · refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
    · intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₀,h₂,h₃,h₄]
    · simpa [fiveTimes,fiveIdx] using h₅
  · refine ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_⟩
    · intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₅,h₄,h₃,h₂]
    · simpa [fiveTimes,fiveIdx] using h₀

theorem fiveOrder {t : Fin 6 → ℝ}
    (ord : t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1) (rev : Bool) :
    Triangle.FiveOrder (fiveTimes t rev) :=
  (fiveTimes_order ord rev).five

end
end Tame.Ray.Box

end
