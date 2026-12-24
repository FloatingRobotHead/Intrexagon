module

public import Intrexagon.OrdinaryReverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j z u w s L R : ℝ} {D : Set ℝ}

theorem OrdArc.no_opposition (h : OrdArc J K p L t R) (g : TerminalB J K p .plane D b d)
    (ma : a ∈ D) (mc : c ∈ D) (la : L ≤ a) (ab : a < b) (bc : b < c) (cr : c ≤ R)
    (dr : d ≤ R) (f : Bond J K p a c) : ¬ OrdinaryFull J K p a c := by
  intro u
  have n := h.off c ⟨la.trans (ab.trans bc).le,cr⟩
  rcases lt_or_ge c d with cd|dc
  · have nz := h.off b ⟨la.trans ab.le,bc.le.trans cr⟩
    exact h.core.guard h.toTarget la ab bc cd dr f g.active.bond n u (g.active.ordinary nz)
  exact g.containing ma mc ab.le dc
    (f.back.ordinary ((back_ordinate _ _ _ _).trans_ne n) (ordinary_back u))

theorem HalfChoice.plan (w : HalfChoice J K p a b c)
    (mb : b ∈ Ioo a c) (off : ordinate J K p b ≠ 0) :
    ∃ P Q, CutSource J K p .plane a b c P Q := by
  cases w with
  | backward m g =>
    exact ⟨_,_,.backward m g Ico_subset_Icc_self (.inl (right_mem_Icc.mpr (mb.1.trans mb.2).le))⟩
  | forward m g => exact ⟨_,_,.forward m g⟩
  | free s m =>
    refine ⟨_,_,.ordinary rfl ⟨mb.1,mb.2,off,s,?_⟩⟩
    intro i mi j mj g
    exact m _ mi _ mj (g.bond.apart (mi.2.trans mj.1)) (.inl g)

theorem CutSource.not_full {P Q : Set ℝ} (src : CutSource J K p .plane a b c P Q)
    (h : OrdArc J K p L t R) (sub : Icc a c ⊆ Icc L R) (mb : b ∈ Ioo a c)
    (mi : i ∈ P) (mj : j ∈ Q) (f : Bond J K p j i) : ¬ OrdinaryFull J K p j i := by
  have ac := (mb.1.trans mb.2).le
  have la := (sub (left_mem_Icc.mpr ac)).1
  have cr := (sub (right_mem_Icc.mpr ac)).2
  cases src with
  | backward m g inc last =>
    have endpt := last.resolve_right (h.off _ (sub (right_mem_Icc.mpr ac)))
    apply h.no_opposition g (inc ⟨mj.1,mj.2.trans mb.2⟩) _ (la.trans mj.1)
      mj.2 mi.1 (mi.2.trans cr) (m.2.trans cr) f
    exact mi.2.eq_or_lt.elim (fun e => e.symm ▸ endpt) fun u => inc ⟨(mb.1.trans mi.1).le,u⟩
  | forward m g =>
    intro u
    exact h.back.no_opposition g.back (mem_image_of_mem _ ⟨(mb.1.trans mj.1).le,mj.2⟩)
      (mem_image_of_mem _ ⟨mi.1,(mi.2.trans mb.2).le⟩) (sub_le_sub_left (mj.2.trans cr) _)
      (sub_lt_sub_left mj.1 _) (sub_lt_sub_left mi.2 _) (sub_le_sub_left (la.trans mi.1) _)
      (sub_le_sub_left (la.trans m.1) _) f.back (ordinary_back u)
  | ordinary _ z =>
    exact z.weak (Ico_subset_Icc_self mi) (Ioc_subset_Icc_self mj) f
      (h.off i (sub ⟨mi.1,(mi.2.trans mb.2).le⟩))

end
end Tame.Level

end
