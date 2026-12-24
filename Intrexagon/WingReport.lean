module

public import Intrexagon.NoDoubleStop

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def CanMoveWing (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) :=
  ∃ s, OpenRule J K p k P Q s ∧
    ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k → LowSafe J K p k P j s

def WideRules (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) :=
  ∃ D, Q ⊆ interior D ∧ ∀ s, OpenRule J K p k P D s

def TwoDepartures (h : ℝ → ℝ) (P : Set ℝ) :=
  ∀ s, ∃ x ∈ P, 0 < orients s h x

def PairedDepartures (h : ℝ → ℝ) (P : Set ℝ) (b c : ℝ) :=
  ∀ s, Facing (orients s h) P b ∨ Facing (orients s h) P c

structure Resists (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) (b c : ℝ) : Prop where
  on : ordinate J K p b = k
  signs : ∀ s, Facing (orients s (level J K p k)) P b ∨
    proj J K p b = proj J K p c ∧ Facing (orients s (level J K p k)) P c
  far : ∀ j ∈ Q, Bond J K p j c → ordinate J K p c = k →
    ∀ s, Facing (orients s (level J K p k)) P c → proj J K p b = proj J K p c

structure WingReport (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) (b c : ℝ) : Prop where
  tryWing : CanMoveWing J K p k P Q ∨ Resists J K p k P Q b c
  both : ordinate J K p b = k → TwoDepartures (level J K p k) P →
    WideRules J K p k P Q ∨
      CanMoveWing J K p k P Q ∧ ∀ s, ¬ Facing (orients s (level J K p k)) P b

theorem Resists.paired (v : Resists J K p k P Q b c) :
    PairedDepartures (level J K p k) P b c :=
  fun s => (v.signs s).imp_right And.right

theorem PairedDepartures.flip (a : PairedDepartures h P b c) :
    PairedDepartures h P c b := fun s => (a s).symm

theorem PairedDepartures.both (a : PairedDepartures h P b c) : TwoDepartures h P := by
  intro s
  have ex (x) (n : Facing (orients s h) P x) : ∃ i ∈ P, 0 < orients s h i := n.exists
  exact (a s).elim (ex _) (ex _)

theorem WideRules.accept (v : WideRules J K p k (Ioo l r) Q)
    (lr : l < r)
    (a : ∀ c ∈ ({l,r} : Set ℝ), ¬ Stalls (level J K p k) (Ioo l r) s c w) :
    SupportsHigh J K p k l r Q s := by
  obtain ⟨D,d,u⟩ := v
  exact SupportsHigh.wide (w := w) lr d u (fun _ _ _ mc _ _ => a _ mc)

theorem WingReport.apart (u : WingReport J K p k (Ioo l r) Q b c) (lr : l < r)
    (cuts : ({l,r} : Set ℝ) = {b,c}) (ne : proj J K p b ≠ proj J K p c) :
    CanMoveWing J K p k (Ioo l r) Q ∨ ∀ s, SupportsHigh J K p k l r Q s := by
  rcases u.tryWing with z|z
  · exact .inl z
  rcases u.both z.on z.paired.both with ⟨D,d,v⟩|a
  · right
    intro s
    apply SupportsHigh.wide (w := 0) lr d v
    intro j mj i mi f e stall
    rw [cuts] at mi
    rcases mi with a|a
    · subst i
      exact stall.2.2 ((z.signs s).resolve_right (fun a => ne a.1))
    obtain rfl := mem_singleton_iff.mp a
    exact ne (z.far _ mj f e _ stall.2.1)
  exact .inl a.1

theorem CanMoveWing.supports (u : CanMoveWing J K p k (Ioo l r) Q) :
    ∃ s, SupportsHigh J K p k l r Q s := by
  obtain ⟨s,f,y⟩ := u
  exact ⟨s,WingPlan.supports y f⟩

theorem MiddlePlan.easy (tk : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (u : CanMoveWing J K p k (Ioo l r) (Ico L l))
    (v : CanMoveWing J K p k (Ioo l r) (Ioc r R)) : MiddlePlan J K p k L l r R := by
  obtain ⟨_,_,a⟩ := u
  obtain ⟨_,_,b⟩ := v
  exact .separate tk a b

end
end Tame.Level

end
