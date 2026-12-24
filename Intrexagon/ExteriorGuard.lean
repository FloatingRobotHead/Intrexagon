module

public import Intrexagon.CanEject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

inductive GuardAt (J : Camera) (K : Knot) (p A b C : ℝ) :
    Set ℝ → Set ℝ → Set ℝ → Prop
  | forward {a} : a ∈ Ico A b → TerminalF J K p .plane (Icc A C) a b →
      GuardAt J K p A b C (Ico A b) (Ioc b C) (Icc A a)
  | backward {d D} : d ∈ Ioc b C → TerminalB J K p .plane D b d →
      Ico A C ⊆ D → (proj J K p C = proj J K p b → ordinate J K p C ≠ 0 → C ∈ D) →
      GuardAt J K p A b C (Ioc b C) (Ico A b) (Icc d C)

variable {A b C e p L t R ε δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip}
  {F : Set Strip} {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ}

theorem Guided.has_outer (h : Guided J K p A b C P Q) :
    ∃ Y, GuardAt J K p A b C P Q Y := by
  cases h with
  | forward a r => exact ⟨_,.forward a r⟩
  | backward d r s w => exact ⟨_,.backward d r s w⟩

theorem GuardAt.outer (h : GuardAt J K p A b C P Q Y) : IsCompact Y ∧ Y ⊆ P := by
  cases h with
  | forward a _ => exact ⟨isCompact_Icc,fun _ m => ⟨m.1,m.2.trans_lt a.2⟩⟩
  | backward d _ _ _ => exact ⟨isCompact_Icc,fun _ m => ⟨d.1.trans_le m.1,m.2⟩⟩

theorem GuardAt.weak (h : GuardAt J K p A b C P Q Y) (m : b ∈ Ioo A C)
    (n : ordinate J K p b ≠ 0) (iY : i ∈ Y) (g : Bond J K p b i) :
    ¬ OrdinaryFull J K p b i := by
  intro z
  have y : ordinate J K p i ≠ 0 := g.on.symm.trans_ne n
  cases h with
  | forward a r =>
    have l := iY.2.trans_lt a.2
    exact r.stop i ⟨iY.1,l.le.trans m.2.le⟩ b (Ioo_subset_Icc_self m)
      ⟨l,g.ordinary y z⟩ ⟨le_rfl,Or.inl (sub_le_sub_left iY.2 _)⟩
  | @backward d D md r s w =>
    have iD : i ∈ D := by
      rcases iY.2.eq_or_lt with e|l
      · subst i; exact w g.same.symm y
      exact s ⟨(m.1.trans md.1).le.trans iY.1,l⟩
    have a : StraddleF J K p .plane b i :=
      g.back.ordinary (by rwa [back_ordinate]) (ordinary_back z)
    exact r.containing (s ⟨m.1.le,m.2⟩) iD le_rfl iY.1 a

theorem OrdinaryData.outer_contact (h : OrdinaryData J K p L t R A b C f P Q F)
    (n : ordinate J K p b ≠ 0) (r : GuardAt J K p A b C P Q Y)
    (m : i ∈ Y) (e : (f i).2 = (f b).2) (l : (f b).1 < (f i).1) :
    OrdinaryContact J K p f (Icc A C) i b := by
  have mb := Ioo_subset_Icc_self h.frame.cut
  obtain ⟨x,y⟩ := h.fiber.2 n i (h.frame.tk.first (r.outer.2 m)) e
  have g := y b mb rfl l
  exact ⟨g,g.on.symm.trans_ne n,r.weak h.frame.cut n m g,x,(h.fiber.2 n b mb rfl).1⟩

def Capped (f : ℝ → Strip) (b : ℝ) (Y : Set ℝ) :=
  ∀ i ∈ Y, (f i).2 = (f b).2 → (f i).1 < (f b).1

theorem GuardAt.not_cut (r : GuardAt J K p A b C P Q Y) (m : i ∈ Y) : i ≠ b := by
  cases r with
  | forward a _ => exact (m.2.trans_lt a.2).ne
  | backward d _ _ _ => exact (d.1.trans_le m.1).ne'

theorem OrdinaryData.cap (h : OrdinaryData J K p L t R A b C f P Q F)
    (n : ordinate J K p b ≠ 0) (r : GuardAt J K p A b C P Q Y) (pos : 0 < δ) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
      OrdinaryData J K p L t R A b C (M ∘ f) P Q F ∧ Capped (M ∘ f) b Y := by
  have a := h.frame.tk
  have mi := r.outer.2.trans a.first
  have mb := Ioo_subset_Icc_self h.frame.cut
  have eq := (h.fiber.2 n b mb rfl).1.here mb
  have off : (f b).2.2 ≠ 0 := (congrArg Prod.snd eq).trans_ne n
  let B := {i ∈ Y | (f b).1 ≤ (f i).1}
  have k : IsCompact B := by
    exact r.outer.1.of_isClosed_subset
      ((a.cont.fst.mono mi).preimage_isClosed_of_isClosed r.outer.1.isClosed
        (isClosed_Ici (a := (f b).1))) (fun _ y => y.1)
  have loc (i) (m : i ∈ B) (v : i ∈ visits f (Icc A C) (f b).2) :
      ∃ V ∈ 𝓝 i, CanEject f (Icc A C) V b (f b).2 := by
    have ne := r.not_cut m.1
    have l := m.2.lt_of_ne (fun q => ne (a.inj v.1 mb (Prod.ext q.symm v.2)))
    exact can_weak (h.frame.cut.1.trans h.frame.cut.2) a.cont mb v.1 ne v.2 h.dust.sparse
      (h.outer_contact n r m.1 v.2 l)
  obtain ⟨M,sz,g,bg⟩ := eject_compact h off k loc pos
  have eb := bg.at_point mb
  refine ⟨M,g.approx,sz,g.fixed,h.ejected n g eb,?_⟩
  intro i m y
  simp only [Function.comp_apply,eb,g.height] at y ⊢
  exact lt_of_not_ge (fun z => (g.removes i (mi m) y).1 ⟨m,z⟩)

end
end Tame.Level

end
