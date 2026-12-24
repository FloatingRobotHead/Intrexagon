module

public import Intrexagon.DoubleSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r z : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {u : Z}
variable {a d : ℝ}

structure Gate (f : ℝ → Strip) (A C : ℝ) (Q : Set ℝ) (b d z : ℝ) : Prop where
  same : (f b).2 = (f d).2
  low : (f b).1 < z
  high : z < (f d).1
  free : MissHeight f (Icc A C) (f b).2 z
  first : ∀ i ∈ Q, (f i).2 = (f b).2 → (f i).1 ≤ z → i = b

def Reach (f : ℝ → Strip) (A C : ℝ) (Q : Set ℝ) (b d : ℝ) :=
  ∃ z, Gate f A C Q b d z

theorem DoubleSite.gate (h : DoubleSite f A C P Q b d) (e : (f b).2 = (f d).2)
    (lo : (f b).1 < z) (hi : z ≤ (f d).1)
    (safe : ∀ i ∈ Omit Q b d, (f i).2 = (f b).2 → z ≤ (f i).1) : Reach f A C Q b d := by
  obtain ⟨x,c,ax,a⟩ := ((h.thin (f b).2).gaps h.tk.comp h.tk.cont h.tk.inj).exists_between lo
  refine ⟨x,e,ax,a.trans_le hi,c,?_⟩
  intro i m u q
  by_contra n
  have k : i ≠ d := fun y => (a.trans_le hi).not_ge (y ▸ q)
  exact a.not_ge ((safe _ ⟨m,n,k⟩ u).trans q)

theorem DoubleSite.or_gate (h : DoubleSite f A C P Q b d)
    (e : (f b).2 = (f d).2) (l : (f b).1 < (f d).1) :
    Reach f A C Q b d ∨ Reach (-f) A C P d b := by
  by_cases g : ∀ i ∈ Omit Q b d, (f i).2 = (f b).2 → (f d).1 ≤ (f i).1
  · exact Or.inl (h.gate e l le_rfl g)
  push Not at g
  obtain ⟨j,m,v,t⟩ := g
  right
  apply h.invert.swap.gate (z := -max (f b).1 (f j).1) (congrArg Neg.neg e.symm)
    (neg_lt_neg (max_lt l t)) (neg_le_neg (le_max_left _ _))
  intro i mi eq
  rw [omit_swap] at mi
  exact neg_le_neg ((h.ord i mi j m ((neg_injective eq).trans (e.symm.trans v.symm))).trans
    (le_max_right _ _))

theorem DoubleSite.distinct_heights (h : DoubleSite f A C P Q b d) (e : (f b).2 = (f d).2) :
    (f b).1 ≠ (f d).1 := fun v => h.ne
      (h.tk.inj (Ioo_subset_Icc_self h.cut) (Ioo_subset_Icc_self h.cut') (Prod.ext v e))

def LiftGate : Prop :=
  ∀ {f A C P Q b d z}, DoubleSite f A C P Q b d → Gate f A C Q b d z →
    CloseRanks f P Q

theorem DoubleSite.co_level (h : DoubleSite f A C P Q b d) (a : LiftGate)
    (e : (f b).2 = (f d).2) (l : (f b).1 < (f d).1) : CloseRanks f P Q := by
  rcases h.or_gate e l with ⟨_,g⟩|⟨_,g⟩
  · exact a h g
  exact (a h.invert.swap g).unturn

theorem DoubleSite.by_gate (h : DoubleSite f A C P Q b d) (a : LiftGate) :
    CloseRanks f P Q := by
  by_cases e : (f b).2 = (f d).2
  · rcases (h.distinct_heights e).lt_or_gt with p|p
    · exact h.co_level a e p
    exact h.swap.co_level a e.symm p
  exact h.different e

end
end Tame.Tip

end
