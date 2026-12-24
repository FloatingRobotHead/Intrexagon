module

public import Intrexagon.OrdinaryLimits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t i j w L R : ℝ} {J : Camera} {K : Knot} {D Q P I : Set ℝ} {f : ℝ → Strip}
  {s : Bool}

theorem signed_plane {y : ℝ} (z : Signed .plane y) : y = 0 :=
  z.resolve_right (by intro e; cases e)

theorem CutSetup.no_from_cut (h : CutSetup J K p L t R b d .plane D I P Q f)
    (m0 : i ∈ marked J K p .plane P Q)
    (mode : Solo J K p L b d .plane ∨ d ≤ i ∨ ordinate J K p i ≠ ordinate J K p b) :
    (i,b) ∉ closure (ordinaryErrors J K p P Q) := by
  intro z
  obtain ⟨⟨mi,x,mx,lt,eq⟩,sg⟩ := m0
  obtain ⟨u,bi,ir⟩ := h.next _ mi
  have y := signed_plane sg
  have mb := (ordinary_closure z).2
  have g := h.limit z bi
  have by0 := g.on.trans y
  have mate : OpenMates J K p b {i} (closure Q) := by
    rintro _ rfl
    exact ⟨x,subset_closure mx,h.earlier _ mx,h.low (subset_closure mx),h.high mi,eq.symm,lt⟩
  have dist : Distinguished J K p .plane (ordinate J K p b) := ⟨Or.inl by0,Or.inl by0⟩
  have info (q) (mq : q ∈ ({i} : Set ℝ)) :
      q ∈ D ∧ q ∈ Ioc b R ∧ ordinate J K p q = ordinate J K p b := by
    obtain rfl : q = i := mq
    exact ⟨u,⟨bi,ir⟩,g.on.symm⟩
  have pick : ∃ s, LeftMissing J K p b (ordinate J K p b) s {i} (closure Q) := by
    rcases mode with one|di|n
    · by_cases full : CompletePair J K p .plane d b
      · obtain ⟨s,fin,hc⟩ := one dist full
        exact h.B.choose_higher h.r h.v h.lb h.dr dist full fin hc isPreconnected_singleton
          mate h.prev info
      obtain ⟨s,f0⟩ := h.B.closed_nonfull h.r h.v h.lb h.dr dist full isPreconnected_singleton
        mate h.prev info
      exact ⟨s,f0.at_left⟩
    · obtain ⟨s,f0⟩ := h.B.past (Q := closure Q) (T := {i}) isPreconnected_singleton dist.1
        (fun _ m => ⟨(h.prev _ m).1,(h.prev _ m).2.2⟩) (by
          rintro _ rfl
          exact ⟨u,di,g.high,g.on.symm⟩)
      exact ⟨s,f0.at_left⟩
    exact (n g.on.symm).elim
  rw [by0] at pick
  obtain ⟨s,w⟩ := pick
  exact w.no_ordinary h.earlier rfl mb g z

theorem CutSetup.avoid_high (h : CutSetup J K p L t R b d .plane D I P Q f)
    (m0 : i ∈ marked J K p .plane P Q)
    (mode : Solo J K p L b d .plane ∨ d ≤ i ∨ ordinate J K p i ≠ ordinate J K p b) :
    f i ∉ envelope f (ordinaryErrors J K p P Q) := by
  have mi := m0.1.1
  have y := signed_plane m0.2
  apply (h.tk.lower h.lower).avoid ordinary_sub (h.tk.first mi)
    ((congrArg Prod.snd (h.lower.fixed (h.tk.first mi))).trans y)
  · intro j z
    obtain ⟨v,lj,jb⟩ := h.prev _ (ordinary_closure z).2
    rcases jb.lt_or_eq with jb|rfl
    · have c := h.next _ mi
      have bond := h.limit z (jb.trans c.2.1)
      have miss := (h.B.deficient h.r h.v v c.1 lj jb c.2.1 c.2.2 h.dr).sign bond m0.2
      obtain ⟨w,e,pin⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
        (pin_level bond.high bond.low miss)).exists
      exact e.2.2.2 ((pin e.2.2.1).trans y)
    exact h.no_from_cut m0 mode z
  exact fun _ z => (h.next _ mi).2.1.not_ge (h.prev _ (ordinary_closure z).2).2.2

theorem CutSetup.avoid_low (h : CutSetup J K p L t R b d .plane D I P Q f)
    (pref : PrefixSign J K p 0 w s P Q) (mode : ¬ HighCase J K p L b 0 s)
    (m0 : j ∈ lowSet J K p 0 w P Q) :
    f j ∉ envelope f (ordinaryErrors J K p P Q) := by
  obtain ⟨mj,x,mx,xw,yx,fx⟩ := m0
  have yj := fx.on.trans yx
  have jb := h.earlier _ mj
  apply (h.tk.lower h.lower).avoid ordinary_sub (h.tk.last mj)
    ((congrArg Prod.snd (h.lower.fixed (h.tk.last mj))).trans yj)
  · intro i z
    rcases h.endP _ (ordinary_closure z).1 with u|rfl
    · exact jb.asymm (h.next _ u).2.1
    exact jb.false
  intro i z
  rcases h.endP _ (ordinary_closure z).1 with mi|rfl
  · have g := h.limit z (jb.trans (h.next _ mi).2.1)
    exact h.no_interior mi mj (g.on.symm.trans yj) z
  have g := h.limit z jb
  have no : ¬ Right (orients (!s) (level J K p 0)) i :=
    fun a => mode (fun _ => ⟨a,j,⟨(h.prev _ (subset_closure mj)).2.1,jb⟩,g⟩)
  have high : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p 0) v := by
    filter_upwards [after_cut no] with v e mv
    have t0 := e (h.next _ mv).2.1
    rwa [orients_not,Pi.neg_apply,neg_nonpos] at t0
  have low : ∀ᶠ v in 𝓝 j, orients s (level J K p 0) v ≤ 0 :=
    (not_frequently.mp (not_or.mp (pref x mx xw yx j mj fx)).1).mono fun _ e => not_lt.mp e
  obtain ⟨v,e,⟨y,b0⟩,o⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    ((high.prod_nhds low).and (oriented_bound g.high g.low 0 s))).exists
  exact e.2.2.2 ((o (y e.1) b0).2 e.2.2.1.on.symm)

end
end Tame.Level

end
