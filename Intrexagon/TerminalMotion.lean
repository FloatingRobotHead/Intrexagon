module

public import Intrexagon.ErrorGroups

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j δ : ℝ} {J : Camera} {K : Knot} {Q P S I : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {M : Strip ≃ₜ Strip}

theorem original_error (mm : Partial M f I P Q S F δ)
    (s : LowerBy (Chord.image J K p) f I)
    (tk : Pieces (Chord.image J K p) I P Q)
    (mi : i ∈ P) (mj : j ∈ Q)
    (bad : (M (f j)).1 < (M (f i)).1) (e : (M (f i)).2 = (M (f j)).2) :
    i ∈ Flow.conflicts (Chord.image J K p) P Q ∧ i ∉ S := by
  obtain ⟨h,y⟩ := mm.remains _ mi _ mj bad e
  have g : M (f j) = f j := mm.lock (subset_closure mj)
  rw [h,g] at e bad
  rw [s.fixed (tk.first mi),s.fixed (tk.last mj)] at e
  exact ⟨⟨mi,j,mj,(s.before (tk.last mj) (tk.first mi) e.symm).mp bad,e⟩,y⟩

end
end Tame.Level

end
