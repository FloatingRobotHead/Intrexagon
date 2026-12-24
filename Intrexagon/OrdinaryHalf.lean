module

public import Intrexagon.FreeZero
public import Intrexagon.AdjustedHalf

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p t b L R ε : ℝ} {J : Camera} {K : Knot} {f : ℝ → Strip}

theorem Parted.left_ordinary (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (o : OrdinaryCut J K p L b t) :
    ClearsSigned J K p .plane f (Icc L t) (Ico L b) (Ioc b t) abovePlane :=
  o.motion r v le_rfl r.tr.le u.left above_closed fun _ mi _ _ _ =>
    (u.split.below _ ⟨mi.1,mi.2.trans o.bc⟩).not_ge

theorem Parted.right_ordinary (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p .plane L t R) (v : Survey J K p t .plane)
    (sp : Split J K p) (o : OrdinaryCut J K p t b R) :
    ClearsSigned J K p .plane f (Icc t R) (Ico t b) (Ioc b R) belowPlane := by
  by_cases z : ε = 0
  · have q := u.unshifted z
    apply o.motion r.toTarget v r.lt.le le_rfl q below_closed
    intro i mi j mj pair
    have ii : i ∈ Icc t R := ⟨mi.1,(mi.2.trans o.bc).le⟩
    have jj : j ∈ Ioc t R := ⟨o.ab.trans mj.1,mj.2⟩
    have lt := (q.before (Ioc_subset_Icc_self jj) ii pair.same).mpr pair.lt
    exact ((u.split.above _ jj).trans lt).not_ge
  exact u.right_one r v sp z (fun _ m => ⟨m.1,(m.2.trans o.bc).le⟩)
    (fun _ m => ⟨(o.ab.trans m.1).le,m.2⟩) (fun e => by cases e)
    (fun _ y => o.flat_errors (r.walk r.lt.le le_rfl) y)
    (fun _ mj a => mj.1.not_ge (closure_minimal Ico_subset_Icc_self isClosed_Icc a).2)
    (fun _ _ _ mj _ => o.ab.trans mj.1)

end
end Tame.Level

end
