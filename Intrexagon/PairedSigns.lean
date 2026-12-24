module

public import Intrexagon.WingReport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem PairedDepartures.quiet (v : PairedDepartures h P b c)
    (off : ∀ s, ¬ Facing (orients s h) P b) :
    ∀ s, ∀ i ∈ ({b,c} : Set ℝ), ¬ Stalls h P s i w := by
  rintro s i (u|u) z
  · subst i
    exact off _ z.2.1
  obtain rfl := mem_singleton_iff.mp u
  exact z.2.2 ((v s).resolve_left (off s))

theorem choose_unblocked (h : ℝ → ℝ) (P : Set ℝ)
    (one : l ∈ pins h w → r ∉ pins h w) :
    ∃ s, ∀ i ∈ ({l,r} : Set ℝ), ¬ Stalls h P s i w := by
  by_contra! n
  obtain ⟨i,mi,a⟩ := n true
  obtain ⟨j,mj,b⟩ := n false
  have d : i ≠ j := by
    rintro rfl
    exact a.2.2 b.2.1
  rcases mi with u|u <;> rcases mj with z|z
  · exact d (u.trans z.symm)
  · exact one (u ▸ a.1) ((mem_singleton_iff.mp z) ▸ b.1)
  · exact one (z ▸ b.1) ((mem_singleton_iff.mp u) ▸ a.1)
  exact d ((mem_singleton_iff.mp u).trans (mem_singleton_iff.mp z).symm)

theorem PairFrame.unique_pin (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (v : Chosen (layer J k) K p w) (eq : proj J K p l = proj J K p r)
    (y : ordinate J K p l = k) :
    l ∈ pins (level J K p k) w → r ∉ pins (level J K p k) w := by
  have ml := h.middle (left_mem_Icc.mpr h.gap.le)
  have mr := h.middle (right_mem_Icc.mpr h.gap.le)
  have a := (live _ ml).mark y
  have b := (live _ mr).mark ((congrArg Prod.snd eq.symm).trans y)
  rw [eq] at a
  exact v.clean.distinct a b (fun z => h.gap.ne (h.inj ml mr (Prod.ext z eq)))

theorem WingReport.shared (u : WingReport J K p k (Ioo l r) (Ico L l) l r)
    (z : WingReport J K p k (Ioo l r) (Ioc r R) r l)
    (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Chosen (layer J k) K p w)
    (eq : proj J K p l = proj J K p r)
    (y : ordinate J K p l = k) (d : PairedDepartures (level J K p k) (Ioo l r) l r) :
    MiddlePlan J K p k L l r R := by
  have yr := (congrArg Prod.snd eq.symm).trans y
  obtain ⟨s,a⟩ := choose_unblocked _ (Ioo l r) (h.unique_pin live v eq y)
  rcases u.both y d.both with x|⟨x,f⟩ <;> rcases z.both yr d.both with b|⟨b,g⟩
  · exact .supported h live v (x.accept h.gap a) (b.accept h.gap a)
  · obtain ⟨t,c⟩ := b.supports
    have n := d.flip.quiet (w := w) g t
    rw [pair_comm] at n
    exact .supported h live v (x.accept h.gap n) c
  · obtain ⟨t,c⟩ := x.supports
    exact .supported h live v c (b.accept h.gap (d.quiet (w := w) f t))
  exact .easy (h.twoRanks live) x b

theorem WingReport.choose (u : WingReport J K p k (Ioo l r) (Ico L l) l r)
    (z : WingReport J K p k (Ioo l r) (Ioc r R) r l)
    (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Chosen (layer J k) K p w) :
    MiddlePlan J K p k L l r R := by
  by_cases eq : proj J K p l = proj J K p r
  · rcases u.tryWing with a|a
    · rcases z.tryWing with b|b
      · exact .easy (h.twoRanks live) a b
      exact u.shared z h live v eq ((congrArg Prod.snd eq).trans b.on) b.paired.flip
    exact u.shared z h live v eq a.on a.paired
  rcases u.apart h.gap rfl eq with a|a <;>
    rcases z.apart h.gap (pair_comm _ _) (Ne.symm eq) with b|b
  · exact .easy (h.twoRanks live) a b
  · obtain ⟨s,c⟩ := a.supports
    exact .supported h live v c (b s)
  · obtain ⟨s,c⟩ := b.supports
    exact .supported h live v (a s) c
  exact .supported h live v (a true) (b true)

end
end Tame.Level

end
