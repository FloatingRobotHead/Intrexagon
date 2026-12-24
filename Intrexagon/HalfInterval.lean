module

public import Intrexagon.TurnCut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def abovePlane : Set Strip := {x | 0 ≤ x.1}
def belowPlane : Set Strip := {x | x.1 ≤ 0}

theorem above_closed : IsClosed abovePlane := isClosed_le continuous_const continuous_fst
theorem below_closed : IsClosed belowPlane := isClosed_le continuous_fst continuous_const

variable {a b d p t L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {f : ℝ → Strip}

theorem Parted.left_forward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (ab : a ∈ Ico L b) (bt : b < t) (g : TerminalF J K p m (Icc L t) a b) :
    ClearsSigned J K p m f (Icc L t) (Ico L b) (Ioc b t) abovePlane := by
  apply g.open_cut r v le_rfl ab.1 bt.le r.tr.le u.left above_closed
  intro i mi j mj pair _
  have ii : i ∈ Ico L t := ⟨mi.1,mi.2.trans bt⟩
  have jj : j ∈ Icc L t := ⟨mi.1.trans (mi.2.trans mj.1).le,mj.2⟩
  have lt := (u.left.before jj (Ico_subset_Icc_self ii) pair.same).mpr pair.lt
  exact ⟨(u.split.below _ ii).not_ge,(lt.trans (u.split.below _ ii)).not_ge⟩

theorem Parted.left_backward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (lb : L < b) (bd : d ∈ Ioc b t) (n : NoLower J K p L t)
    (g : TerminalB J K p m (Icc L t) b d) :
    ClearsSigned J K p m f (Icc L t) (Ioc b t) (Ico L b) abovePlane := by
  apply g.open_cut r v le_rfl lb.le bd.2 r.tr.le u.left above_closed
  intro i mi j mj pair _
  have jj : j ∈ Ico L t := ⟨mj.1,mj.2.trans (mi.1.trans_le mi.2)⟩
  have it := mi.2.lt_of_ne (by rintro rfl; exact n _ jj pair)
  exact ⟨(u.split.below _ ⟨lb.le.trans mi.1.le,it⟩).not_ge,(u.split.below _ jj).not_ge⟩

theorem Parted.unshifted (u : Parted J K p L t R ε f) (z : ε = 0) :
    LowerBy (Chord.image J K p) f (Icc t R) := by
  apply u.right.of_eq
  intro i _
  simp [shifted,shiftedY,z,Chord.image,ordinate]

theorem Parted.right_forward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m) (z : ε = 0)
    (ab : a ∈ Ico t b) (br : b < R) (g : TerminalF J K p m (Icc t R) a b) :
    ClearsSigned J K p m f (Icc t R) (Ico t b) (Ioc b R) belowPlane := by
  have q := u.unshifted z
  apply g.open_cut r v r.lt.le ab.1 br.le le_rfl q below_closed
  intro i mi j mj pair _
  have ii : i ∈ Icc t R := ⟨mi.1,(mi.2.trans br).le⟩
  have jj : j ∈ Ioc t R := ⟨mi.1.trans_lt (mi.2.trans mj.1),mj.2⟩
  have lt := (q.before (Ioc_subset_Icc_self jj) ii pair.same).mpr pair.lt
  exact ⟨((u.split.above _ jj).trans lt).not_ge,(u.split.above _ jj).not_ge⟩

theorem Parted.right_backward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m) (z : ε = 0)
    (tb : t < b) (bd : d ∈ Ioc b R)
    (n : NoHigher J K.back (-p) (backwards R) (backwards t))
    (g : TerminalB J K p m (Icc t R) b d) :
    ClearsSigned J K p m f (Icc t R) (Ioc b R) (Ico t b) belowPlane := by
  apply g.open_cut r v r.lt.le tb.le bd.2 le_rfl (u.unshifted z) below_closed
  intro i mi j mj pair _
  have ii : i ∈ Ioc t R := ⟨tb.trans mi.1,mi.2⟩
  have tj := mj.1.lt_of_ne (by
    rintro rfl
    exact n _ ⟨sub_le_sub_left ii.2 _,sub_lt_sub_left ii.1 _⟩ pair.back)
  exact ⟨(u.split.above _ ii).not_ge,(u.split.above _
    ⟨tj,mj.2.le.trans (bd.1.le.trans bd.2)⟩).not_ge⟩

end
end Tame.Level

end
