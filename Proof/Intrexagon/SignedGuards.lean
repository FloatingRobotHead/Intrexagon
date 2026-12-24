module

public import Intrexagon.CutSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p t a b d L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q : Set ℝ} {f : ℝ → Strip}

theorem Parted.below_center (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (hb : b ∈ Ioo L t) (e : (f b).2 = (f t).2) :
    Bond J K p b t := by
  have mi : b ∈ Ico L t := ⟨hb.1.le,hb.2⟩
  have it : t ∈ Icc L t := ⟨r.lt.le,le_rfl⟩
  have g : (f b).1 < (f t).1 := (u.split.below b mi).trans_eq u.split.zero.symm
  exact Bond.of_lower u.left it (Ico_subset_Icc_self mi) (r.live _ ⟨r.lt.le,r.tr.le⟩)
    (r.live _ ⟨hb.1.le,(hb.2.trans r.tr).le⟩) g e.symm

theorem Parted.above_center (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (hb : b ∈ Ioo t R) (e : (f b).2 = (f t).2) :
    Bond J K p t b := by
  have mi : b ∈ Ioc t R := ⟨hb.1,hb.2.le⟩
  have it : t ∈ Icc t R := ⟨le_rfl,r.tr.le⟩
  have g : (f t).1 < (f b).1 := u.split.zero.trans_lt (u.split.above b mi)
  have lt := (u.right.before it (Ioc_subset_Icc_self mi)
    (by rw [← u.right.fixed it,← u.right.fixed (Ioc_subset_Icc_self mi)]; exact e.symm)).mp g
  have mb : b ∈ Icc L R := ⟨(r.lt.trans hb.1).le,hb.2.le⟩
  exact ⟨r.live _ ⟨r.lt.le,r.tr.le⟩,r.live _ mb,(u.refines r mb e).symm,lt⟩

theorem FlatLower.no_cut (h : FlatLower J K p L t) (v : Chosen J K p t)
    (hb : b ∈ Ioo L t) (hd : d ∈ Ioo b t) (B : StraddleB J K p m b d)
    (g : Bond J K p b t) : False := by
  have e := B.bond
  have low : Bond J K p d t := ⟨e.low,g.high,e.same.trans g.same,e.lt.trans g.lt⟩
  have f := h b ⟨hb.1.le,hb.2⟩ g
  have l := h d ⟨(hb.1.trans hd.1).le,hd.2⟩ low
  have a := B.act (g.on.trans (chosen_zero v)) (Or.inl rfl)
  rw [level_zero] at a
  rcases a with ⟨_,z⟩|⟨_,z⟩
  · exact z.elim (flat_iff.mp l).1 (flat_iff.mp f).2
  exact z.elim (flat_iff.mp l.neg).1 (flat_iff.mp f.neg).2

theorem LeftGuard.signed (h : LeftGuard J K p m L b t)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (u : Parted J K p L t R ε f) (hb : b ∈ Ioo L t) :
    ∃ P Q, SignedCut J K p m L b t P Q f abovePlane := by
  cases h with
  | lower ma g =>
    exact ⟨_,_,.forward ma g,u.room_left hb,u.left_forward r.toTarget v ma hb.2 g⟩
  | upper n md g =>
    have no := fun e => n b ⟨hb.1.le,hb.2⟩ (u.below_center r.toTarget hb e)
    exact ⟨_,_,.backward md g Ico_subset_Icc_self (Or.inl (right_mem_Icc.mpr r.lt.le)),
      u.reverse_left hb no,u.left_backward r.toTarget v hb.1 md n g⟩
  | single z o md g =>
    have no := fun e => z.no_cut v.reg.v hb md g.active (u.below_center r.toTarget hb e)
    exact ⟨_,_,.backward ⟨md.1,md.2.le⟩ g (Subset.refl _) (Or.inr (chosen_zero v.reg.v)),
      u.reverse_left hb no,u.left_single r.toTarget v sp hb.1 md z o g⟩
  | ordinary e o =>
    subst m
    exact ⟨_,_,.ordinary rfl o,u.room_left hb,u.left_ordinary r.toTarget v o⟩

theorem RightGuard.signed (h : RightGuard J K p m t b R)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (u : Parted J K p L t R ε f) (hb : b ∈ Ioo t R) :
    ∃ P Q, SignedCut J K p m t b R P Q f belowPlane := by
  cases h with
  | lower n md g =>
    have no : (f b).2 ≠ (f t).2 := fun e =>
      n _ ⟨sub_le_sub_left hb.2.le _,sub_lt_sub_left hb.1 _⟩ (u.above_center r hb e).back
    exact ⟨_,_,.backward md g Ico_subset_Icc_self (Or.inl (right_mem_Icc.mpr r.tr.le)),
      u.reverse_right hb no,u.backward_all r v sp hb.1 md n g⟩
  | upper ma g =>
    exact ⟨_,_,.forward ma g,u.room_right hb,u.forward_all r v sp ma hb.2 g⟩
  | ordinary e o =>
    subst m
    exact ⟨_,_,.ordinary rfl o,u.room_right hb,u.right_ordinary r v sp o⟩

end
end Tame.Level

end
