module

public import Intrexagon.OneSignIntervals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b d t L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {P Q : Set ℝ} {s : Bool} {f : ℝ → Strip}

theorem Parted.left_single (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m) (sp : Split J K p)
    (lb : L < b) (bd : d ∈ Ioo b t)
    (z : FlatLower J K p L t) (o : OneSide (signal J K p) L t)
    (B : TerminalB J K p m (Ico L t) b d) :
    ClearsSigned J K p m f (Icc L t) (Ioc b t) (Ico L b) abovePlane := by
  have bt := bd.1.trans bd.2
  obtain ⟨s,one⟩ := o.sign
  have y := chosen_zero v.reg.v
  have live (i) (mi : i ∈ Icc L t) := r.live i (Icc_subset_Icc_right r.tr.le mi)
  have align : Aligned J K p s (Icc L t) f := by
    apply Aligned.plain u.left live
    intro i mi
    rcases mi.2.lt_or_eq with it|rfl
    · exact uniform_ordinate (one _ ⟨mi.1,it⟩) (live _ mi)
    rw [y,mul_zero]
  have tk := r.track v.reg.v
  have pieces : Pieces f (Icc L t) (Ioc b t) (Ico L b) :=
    Pieces.lower ⟨isCompact_Icc,tk.cont.mono tk.left,tk.inj.mono tk.left,
      fun _ m => ⟨lb.le.trans m.1.le,m.2⟩,fun _ m => ⟨m.1,(m.2.trans bt).le⟩⟩ u.left
  have off := B.off_orders r v le_rfl lb.le bd.2.le r.tr.le
    (fun _ m => ⟨m.1,m.2.trans_lt bt⟩) (by
      intro i mi n x mx
      have it := mi.2.lt_of_ne (by rintro rfl; exact n y)
      exact ⟨(lb.trans mx.1).le,mx.2.trans_lt it⟩)
  have flat : FlatErrors J K p (Ioc b t) (Ico L b) := by
    intro j mj i mi g h
    have jt : j ∈ Ico L t := ⟨mj.1,mj.2.trans bt⟩
    rcases mi.2.lt_or_eq with it|rfl
    · exact B.flat_offender r v mj.1 mj.2 mi.1 (bd.2.trans r.tr).le
        jt ⟨(lb.trans mi.1).le,it⟩ (fun _ m => one _ ⟨mj.1.trans m.1,
          m.2.trans (max_lt it bd.2)⟩) g h
    rw [level_zero]
    exact z _ jt g
  apply align.clear pieces
    (fun _ _ sub x => (sp.thin r.short r.live x).mono (sub.trans tk.left))
    off flat (fun _ mj a => mj.2.not_ge
      (closure_minimal Ioc_subset_Icc_self isClosed_Icc a).1) above_closed
  intro i mi j mj _
  refine ⟨(u.split.below _ ⟨mj.1,mj.2.trans bt⟩).not_ge,fun n => ?_⟩
  exact (u.split.below _ ⟨(lb.trans mi.1).le,mi.2.lt_of_ne
    (by rintro rfl; exact n y)⟩).not_ge

theorem Parted.right_one (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (ne : ε ≠ 0) (subP : P ⊆ Icc t R) (subQ : Q ⊆ Icc t R)
    (off : OffOrders J K p m (Icc t R) P Q)
    (z : ∀ s, UniformSide J K p s (Icc t R) → FlatErrors J K p P Q)
    (sep : ∀ j ∈ Q, j ∉ closure P)
    (free : ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → t < j) :
    ClearsSigned J K p m f (Icc t R) P Q belowPlane := by
  obtain ⟨s,e,o⟩ := r.sign u.sign ne
  have align := u.aligned_right r v.reg.v e
  have tk := r.shift_track v.reg.v u.sign
  have pieces : Pieces f (Icc t R) P Q :=
    Pieces.lower ⟨isCompact_Icc,tk.cont.mono tk.right,tk.inj.mono tk.right,subP,subQ⟩ u.right
  apply align.clear pieces
    (fun _ _ sub x => (sp.thin r.short r.live x).mono (sub.trans tk.right)) off
    (z s (fun _ m => o _ (tk.right m))) sep below_closed
  intro i mi j mj b0
  refine ⟨(u.split.above _ ⟨free i mi j mj b0,(subQ mj).2⟩).not_ge,fun y => ?_⟩
  have t0 := chosen_zero v.reg.v
  exact (u.split.above _ ⟨(subP mi).1.lt_of_ne (by rintro rfl; exact y t0),(subP mi).2⟩).not_ge

theorem Parted.forward_all (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (ab : a ∈ Ico t b) (br : b < R) (g : TerminalF J K p m (Icc t R) a b) :
    ClearsSigned J K p m f (Icc t R) (Ico t b) (Ioc b R) belowPlane := by
  by_cases z : ε = 0
  · exact u.right_forward r.toTarget v z ab br g
  have tb := ab.1.trans_lt ab.2
  apply u.right_one (P := Ico t b) (Q := Ioc b R) r v sp z
    (fun _ m => ⟨m.1,(m.2.trans br).le⟩)
    (fun _ m => ⟨(tb.trans m.1).le,m.2⟩)
    (g.off_orders r.toTarget v r.lt.le ab.1 br.le le_rfl)
    (fun _ one => g.flat_interval r.toTarget v r.lt.le ab.1 br.le le_rfl one)
    (fun _ mj a => mj.1.not_ge (closure_minimal Ico_subset_Icc_self isClosed_Icc a).2)
    (fun _ _ _ mj _ => tb.trans mj.1)

theorem Parted.backward_all (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (tb : t < b) (bd : d ∈ Ioc b R)
    (n : NoHigher J K.back (-p) (backwards R) (backwards t))
    (g : TerminalB J K p m (Icc t R) b d) :
    ClearsSigned J K p m f (Icc t R) (Ioc b R) (Ico t b) belowPlane := by
  by_cases z : ε = 0
  · exact u.right_backward r.toTarget v z tb bd n g
  have br := bd.1.trans_le bd.2
  apply u.right_one (P := Ioc b R) (Q := Ico t b) r v sp z
    (fun _ m => ⟨(tb.trans m.1).le,m.2⟩)
    (fun _ m => ⟨m.1,(m.2.trans br).le⟩)
    (g.off_orders r.toTarget v r.lt.le tb.le bd.2 le_rfl
      (Icc_subset_Icc_right br.le) (fun _ m _ _ e => ⟨(tb.trans e.1).le,e.2.trans m.2⟩))
    (fun _ one => g.flat_interval r.toTarget v r.lt.le tb.le bd.2 le_rfl one)
    (fun _ mj a => mj.2.not_ge (closure_minimal Ioc_subset_Icc_self isClosed_Icc a).1)
  intro i mi j mj pair
  exact mj.1.lt_of_ne (by
    rintro rfl
    exact n _ ⟨sub_le_sub_left mi.2 _,sub_lt_sub_left (tb.trans mi.1) _⟩ pair.back)

end
end Tame.Level

end
