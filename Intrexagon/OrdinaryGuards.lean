module

public import Intrexagon.GuardRepair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j x y z L l r R : ℝ} {f g : ℝ → Strip} {B : Set ℝ}
  {v : Z}

theorem PreparedPair.repair_left (h : PreparedPair J K p L l t r R f)
    (e : OrdinaryEnds J K p L l t r R) : Repairable f L l r R l := by
  by_cases n : ordinate J K p l = 0
  · exact h.repair_clear (h.signed (.inl rfl) n)
  obtain ⟨d,m,z,limit,remote⟩ := e.left n
  have ld := e.times.1.trans_le m.1
  have ll := h.frame.left.le
  have rr := h.frame.right.le
  have lr := h.frame.gap
  have q : GuardPlan J K p L l r R l l d (Icc d r) (Icc r R) := by
    refine ⟨⟨isCompact_Icc,isCompact_Icc,Icc_subset_Icc (ll.trans ld.le) rr,
      Icc_subset_Icc (ll.trans lr.le) le_rfl,fun v => ld.not_ge v.1,
      fun v => lr.not_ge v.1,?_,?_⟩,ld,Or.inl rfl,Ioo_subset_Ioo le_rfl m.2.le,?_,?_⟩
    · intro i v y
      have ir := v.2.lt_of_ne (fun x => e.distinct (x ▸ y.1.same))
      exact (limit _ ⟨ld.trans_le v.1,ir⟩ y).not_ge v.1
    · intro j v y
      exact remote _ ⟨v.1.lt_of_ne (fun x => e.distinct (x.symm ▸ y.1.same.symm)),v.2⟩ y
    · exact fun _ a b => ⟨a.1,lt_of_not_ge fun x => b ⟨x,a.2.le⟩⟩
    intro x y xy s j v
    have t := v.1.resolve_right fun w => v.2 (Ioc_subset_Icc_self w)
    exact h.target.protect_left h.survey ll ld le_rfl (m.2.le.trans rr) (z.B n) n x y xy s j t
  exact q.repairable (h.jointData e.distinct (.inl rfl) n)

theorem PreparedPair.repair_forward (h : PreparedPair J K p L l t r R f)
    (dist : proj J K p l ≠ proj J K p r) (n : ordinate J K p r ≠ 0)
    (remote : ∀ j ∈ Ico L l, ¬ Force J K p j r)
    (g : ForwardAt J K p l r) : Repairable f L l r R r := by
  obtain ⟨i,m,z,limit⟩ := g
  have ll := h.frame.left.le
  have rr := h.frame.right.le
  have lr := h.frame.gap
  have q : GuardPlan J K p L l r R r i r (Icc l i) (Icc L l) := by
    refine ⟨⟨isCompact_Icc,isCompact_Icc,Icc_subset_Icc ll (m.2.le.trans rr),
      Icc_subset_Icc le_rfl (lr.le.trans rr),fun v => m.2.not_ge v.2,
      fun v => lr.not_ge v.2,?_,?_⟩,m.2,Or.inr rfl,Ioo_subset_Ioo m.1.le le_rfl,?_,?_⟩
    · intro j v y
      have lj := v.1.lt_of_ne (fun x => dist (x.symm ▸ y.1.same.symm))
      exact (limit _ ⟨lj,v.2.trans_lt m.2⟩ y).not_ge v.2
    · intro j v y
      exact remote _ ⟨v.1,v.2.lt_of_ne (fun x => dist (x ▸ y.1.same))⟩ y
    · exact fun _ a b => ⟨lt_of_not_ge (fun x => b ⟨a.1.le,x⟩),a.2⟩
    intro x y xy s j v
    have t := v.1.resolve_left fun w => v.2 (Ico_subset_Icc_self w)
    exact h.target.protect_right h.survey (ll.trans m.1.le) le_rfl m.2 rr
      (z.forward n) n x y xy s j t
  exact q.repairable (h.jointData dist (.inr rfl) n)

theorem PreparedPair.guarded (h : PreparedPair J K p L l t r R f)
    (e : OrdinaryEnds J K p L l t r R) :
    Repairable f L l r R l ∧
      (ordinate J K p r ≠ 0 → (∀ j ∈ Ico L l, ¬ Force J K p j r) →
        ForwardAt J K p l r → Repairable f L l r R r) :=
  ⟨h.repair_left e, h.repair_forward e.distinct⟩

end
end Tame.Level

end
