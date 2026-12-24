module

public import SweepConeDef
public import LateRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Triangle ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {m : ℕ}

structure ScaleArray.SweepRestrict (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (m n k : ℕ) : Prop where
  below : ∀ z : (A.test m n k).S,
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    A.mark z (!rev) < A.mark z rev →
    (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1) →
    ¬ (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1 ∧
    ¬ (A.test m n k).side E.H E.d z.val (sweepAxis rev) (-1)
  above : ∀ z : (A.test m n k).S,
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    A.mark z rev < A.mark z (!rev) →
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1 →
    (A.test m n k).sweepNonneg E z (!rev)

namespace MixedEnds

variable (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K) (ready : A.Ready m)
include mix no ready

theorem sweep_restrict (n : ℕ) :
    ∀ᶠ k in atTop, A.SweepRestrict E rev m n k := by
  filter_upwards [ready.opposite no mix.distinct n E rev (mix.final _),
    ready.axis no mix.distinct n E.flip,ready.axis no mix.distinct n E] with k opp back ax
  constructor
  · intro z inside lt vh
    constructor
    · intro dh
      have signed : A.Signed E (if rev then 1 else -1) (-(if rev then 1 else -1)) 0 5 z := by
        refine ⟨inside,by decide,?_⟩
        cases rev
        · simpa [sweepAxis,Model.orient] using And.intro dh vh
        · simpa [sweepAxis,Model.orient] using And.intro vh dh
      have gap := ((opp 0 5 z signed).2 mix).2.1
      exact lt_asymm lt ((lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap)
    · intro dh
      apply (ax (!rev) 0 5 z _ (by simpa using lt)).1 (by simpa using mix.other)
      refine ⟨inside,by decide,?_⟩
      cases rev
      · simpa [sweepAxis,Model.orient] using And.intro dh vh
      · simpa [sweepAxis,Model.orient] using And.intro vh dh
  · intro z inside lt dh
    rw [sweepNonneg, Bool.not_not]
    intro j ne sj
    have turn (i : Fin 6) (s : (A.test m n k).side E.H E.d z.val i (-Model.orient i)) :
        (A.test m n k).side E.flip.H E.flip.d z.val i (Model.orient i) := by
      simpa only [side,PlaneEquation.flip,LinearMap.neg_apply,
        show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by rw [neg_sub_neg,neg_sub],
        neg_mul,mul_neg] using s
    have first := turn (sweepAxis rev) (by cases rev <;> simpa [sweepAxis,Model.orient] using dh)
    have other := turn j sj
    cases rev
    · apply (back false 0 j z _ lt).1 mix.initial
      exact ⟨inside,Fin.pos_of_ne_zero ne,by simpa [sweepAxis] using first,by simpa using other⟩
    apply (back true j 5 z _ lt).1 mix.initial
    exact ⟨inside,(show ∀ i : Fin 6, i ≠ 5 → i < 5 by decide) _ ne,
      by simpa using other,by simpa [sweepAxis] using first⟩

end MixedEnds
end
end Tame.Ray.Box

end
