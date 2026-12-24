module

public import Intrexagon.OutsideLine
public import Intrexagon.ActiveLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

structure OffPair (J : Camera) (K : Knot) (p b d : ℝ) : Prop where
  first : Chord.front J K p b
  last : Chord.front J K p d
  same : proj J K p d = proj J K p b
  height : alt J K p d < alt J K p b
  off : (proj J K p b).2 ≠ 0

def OrdinaryB (J : Camera) (K : Knot) (p b d : ℝ) :=
  OffPair J K p b d ∧ OrdinaryFull J K p d b

variable {J : Camera} {K : Knot} {p a b t : ℝ}

theorem Across.reverse {R : ℝ → ℝ → Prop}
    (h : Across t (fun i j => R (backwards j) (backwards i))) :
    Across (backwards t) R := by
  intro a at' b tb
  obtain ⟨i,⟨bi,it⟩,j,⟨tj,ja⟩,r⟩ := h (backwards b) (sub_lt_comm.mp tb)
    (backwards a) (lt_sub_comm.mp at')
  exact ⟨backwards j,⟨lt_sub_comm.mp ja,back_order tj⟩,
    backwards i,⟨back_order it,sub_lt_comm.mp bi⟩,r⟩

theorem LowerFrom.back (h : LowerFrom J K p t (𝓝[>] t)) (v : Chosen J K p t) :
    LowerFrom J K.back (-p) (backwards t) (𝓝[<] (backwards t)) := by
  unfold LowerFrom
  rw [site_eq (back_on v.mark)]
  exact (back_nhds t).1.frequently (h.mono fun _ u => u.back)

end
end Tame.Level

end
