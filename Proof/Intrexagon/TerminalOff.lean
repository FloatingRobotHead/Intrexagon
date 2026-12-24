module

public import Intrexagon.FinalSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def MissingSign (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (T Q : Set ℝ) :=
  ∀ i ∈ T, ∀ j ∈ Q, Bond J K p j i → ¬ Access J K p k s j i

variable {a b c d p t k i j x L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {T D Q : Set ℝ} {s : Bool}

theorem sign_choice (z : ∃ s, MissingSign J K p k s T (closure Q)) :
    chosenSign J K p k T Q := by
  obtain ⟨s,h⟩ := z
  cases s with
  | true => exact Or.inl h
  | false => exact Or.inr h

theorem gap_left_of_level (l : front J K p b) (bc : b < c)
    (ne : ordinate J K p b ≠ k) : NonflatGap (level J K p k) b c := by
  have z : level J K p k b ≠ 0 := fun e => ne (l.level_iff.mp e)
  have n := (continuous_signal (layer J k) K p).continuousAt.eventually_ne z
  exact ((show ∀ᶠ x in 𝓝[>] b, x ∈ Ioo b c from Ioo_mem_nhdsGT bc).and
    (n.filter_mono nhdsWithin_le_nhds)).exists

theorem BPair.through (h : BPair J K p m b d) (sg : Signed m k) (dc : d ≤ c) :
    NonflatGap (level J K p k) b c := by
  by_cases e : ordinate J K p b = k
  · obtain ⟨u,⟨bu,ud⟩,z⟩ := (h.active.act e sg).gap
    exact ⟨u,⟨bu,ud.trans_le dc⟩,z⟩
  exact gap_left_of_level h.active.bond.high (h.lt.trans_le dc) e

theorem TerminalB.past (h : TerminalB J K p m D b d) (con : IsPreconnected T)
    (sg : Signed m k) (a : ∀ x ∈ Q, x ∈ D ∧ x ≤ b)
    (c : ∀ i ∈ T, i ∈ D ∧ d ≤ i ∧ front J K p i ∧ ordinate J K p i = k) :
    ∃ s, MissingSign J K p k s T Q := by
  obtain ⟨s,f⟩ := level_final con
    (fun _ mi => (c _ mi).2.2.1.level_iff.mpr (c _ mi).2.2.2)
    (fun _ mi => h.toBPair.through sg (c _ mi).2.1)
  exact ⟨s,fun i mi j mj => h.after (a _ mj).1 (c _ mi).1 (a _ mj).2 (c _ mi).2.1 sg
    (c _ mi).2.2.2 (f i mi)⟩

theorem toward_other (v : Survey J K p t m) (r : Target J K p L t R)
    (B : BPair J K p m b d) (dr : d ≤ R) (ab : a ∈ Icc L b) (bc : c ∈ Ioo b d)
    (f : Bond J K p a c) (sg : Signed m k) (e : ordinate J K p c = k)
    (ne : ordinate J K p b ≠ k)
    (h : Allowed (level J K p k) a c (ordinate J K p b - k)) : False := by
  subst k
  have lt := ab.2.lt_of_ne (fun x => ne (x ▸ f.on))
  have w := r.interlace ab.1 lt bc.1 bc.2 dr f B.active.bond
  exact v.absent (w.different v.reg v.levels.1 ne B.active (Or.inr ⟨sg,h⟩))

theorem TerminalB.off (g : TerminalB J K p m D b d)
    (v : Survey J K p t m) (r : Target J K p L t R) (dr : d ≤ R)
    (sg : Signed m k) (ne : ordinate J K p b ≠ k)
    (con : IsPreconnected T)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Icc L b)
    (c : ∀ i ∈ T, i ∈ D ∧ b < i ∧ front J K p i ∧ ordinate J K p i = k) :
    ∃ s, MissingSign J K p k s T Q := by
  by_cases late : ∀ i ∈ T, d ≤ i
  · exact g.past con sg (fun _ h => ⟨(a _ h).1,(a _ h).2.2⟩)
      (fun _ h => ⟨(c _ h).1,late _ h,(c _ h).2.2⟩)
  push Not at late
  obtain ⟨j,mj,jd⟩ := late
  have early (i) (mi : i ∈ T) : i ∈ Ioo b d := by
    refine ⟨(c _ mi).2.1,lt_of_not_ge fun di => ne ?_⟩
    exact g.active.bond.on.symm.trans (c d (con.ordConnected.out mj mi ⟨jd.le,di⟩)).2.2.2
  have z (i) (mi : i ∈ T) (j) (mj : j ∈ Q) (f : Bond J K p j i) :=
    toward_other v r g.toBPair dr (a _ mj).2 (early _ mi) f sg (c _ mi).2.2.2 ne
  rcases ne.lt_or_gt with h|h
  · exact ⟨false,fun i u j b f l => z i u j b f (Or.inr ⟨sub_neg.mpr h,l⟩)⟩
  exact ⟨true,fun i u j b f l => z i u j b f (Or.inl ⟨sub_pos.mpr h,l⟩)⟩

end
end Tame.Level

end
