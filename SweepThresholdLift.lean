module

public import SweepFiber
public import SweepThresholdLimit
public import SweepRearGrowth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Topology Filter
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ} {m n k : ℕ}

structure Lifted (A : ScaleArray K L) (m : ℕ) (rev : Bool) (P : Space) (u : Fin 6 → ℝ) : Prop where
  ord : if rev then StrictMono u ∧ u 5 < u 0 + 1 else StrictAnti u ∧ u 0 < u 5 + 1
  bounds : ∀ i, u i ∈ Icc (0:ℝ) 2
  first : K.curve (u 0) ∈ A.I
  last : K.curve (u 5) = P
  arc : ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J
  growth : ∃ b : LineParam, |increase K b (min (u 2) (u 3))
      (max (u 2) (u 3) - min (u 2) (u 3))| ≤ 2 * rate A.H m

theorem Alternating.lifted {p z : (A.test m n k).S}
    (a : Alternating A E rev t y p z) (h : Persistent A E rev x y t) :
    ∃ u : Fin 6 → ℝ, Lifted A m rev (point K rev t) u ∧
      K.curve (u 0) = ((A.test m n k).base z).val 0 ∧
      K.curve (u 1) = A.hitPoint (!rev) z ∧
      K.curve (u 2) = (if rev then ((A.test m n k).base z).val 2 else ((A.test m n k).base z).val 3) ∧
      K.curve (u 3) = (if rev then ((A.test m n k).base z).val 3 else ((A.test m n k).base z).val 2) ∧
      K.curve (u 4) = A.hitPoint rev z := by
  obtain ⟨q,hit,move,whereAt⟩ := h.arm.place_hit z a.last
  have ht : t < q := by
    by_contra! le
    apply a.distinct
    apply h.arm.common_hit h.interior _ a.location
    rcases whereAt with ⟨_,hi,_⟩|mid|⟨late,_⟩
    · exact Or.inl hi
    · exact Or.inr ⟨q,⟨mid.1,le⟩,hit⟩
    exact (late.not_ge (le.trans h.interior.2.le)).elim
  obtain ⟨v,hv,eq⟩ := move t ⟨h.interior.1,ht⟩
  let w := A.clock6 z
  obtain ⟨h₀,h₂,h₃,h₄,h₅⟩ := A.clock_order z
  obtain ⟨hi,_,hj,hj'⟩ := A.pin.ends _ _ a.last
  have off : K.curve (w 0) ∉ A.J := A.pin.left.outside A.pin.right h.arm.distinct hi
  have arc : ∀ f ∈ uIcc (w 3) (w 4), K.curve f ∈ A.J :=
    A.pin.right.in_turn (listed_closed A.pin.listed) off hj hj'
      ⟨h₀.trans h₂,h₃.trans (h₄.trans h₅)⟩ ⟨(h₀.trans h₂).trans h₃,h₄.trans h₅⟩
  have start : w 0 ∈ Icc (0:ℝ) 1 := z.val.1.1.1.property
  have bound : Icc (w 0) (w 0+1) ⊆ Icc (0:ℝ) 2 :=
    Icc_subset_Icc start.1 ((add_le_add_left start.2 1).trans_eq one_add_one_eq_two)
  have growth : ∃ b, |increase K b (min (w 3) (w 4))
      (max (w 3) (w 4) - min (w 3) (w 4))| ≤ 2 * rate A.H m := by
    rw [min_eq_left h₃.le,max_eq_right h₃.le]
    exact A.rear_growth z
  cases rev
  · change v ∈ Ioo (w 0 + 0) (w 2 + 0) at hv
    rw [add_zero,add_zero] at hv
    let u : Fin 6 → ℝ := ![w 0 + 1,w 5,w 4,w 3,w 2,v]
    have anti : StrictAnti u := six_decreasing h₅ h₄ h₃ h₂ hv.2
    rw [uIcc_comm] at arc
    rw [min_comm,max_comm] at growth
    refine ⟨u,⟨⟨anti,add_lt_add_left hv.1 1⟩,?_,(K.periodic _).symm ▸ hi,eq,arc,growth⟩,
      K.periodic _,rfl,rfl,rfl,rfl⟩
    exact fun i => bound ⟨hv.1.le.trans (anti.antitone (show i ≤ 5 from Fin.le_last _)),
      anti.antitone (Fin.zero_le _)⟩
  change v ∈ Ioo (-(w 0 + 1)) (-(w 5 + 0)) at hv
  rw [add_zero] at hv
  let u : Fin 6 → ℝ := ![w 0,w 2,w 3,w 4,w 5,-v]
  have h₆ : w 5 < -v := by simpa using neg_lt_neg hv.2
  have mono : StrictMono u := six_increasing h₀ h₂ h₃ h₄ h₆
  have endlt : -v < w 0 + 1 := neg_lt.mp hv.1
  refine ⟨u,⟨⟨mono,endlt⟩,?_,hi,eq,arc,growth⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact fun i => bound ⟨mono.monotone (Fin.zero_le _),
    (mono.monotone (show i ≤ 5 from Fin.le_last _)).trans endlt.le⟩

end
end Tame.Ray.Box.Mixed.Sweep

end
