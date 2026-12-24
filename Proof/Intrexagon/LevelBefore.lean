module

public import Intrexagon.ChordModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level.Before
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark (-p*w) (-D) 0,mark 1 0 (-1),mark (-w) H 0,mark 0 0 1,
    mark 0 0 (-1),eye]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : 0 < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (sm : 0 < 1-p)
      (hd : 0 < D) (hh : 0 < H) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (-2,-(2*p*w),-(2*D),
          -(2*w),-(1+2*w),-1,-(2*H),-(w*(1-p)),-(w*(1-p))) := by
      simp [minors,base,model,four,eye_areas,four_marks]
      repeat' apply And.intro
      all_goals ring
    apply test_expansion (-1) eq <;> rw [neg_one_mul,neg_neg] <;> positivity
  filter_upwards [cp.eventually_lt_const zero_lt_one,cd.eventually_const_lt low,
    cz.eventually_const_lt high] with i l h e
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr l) h e

end
end Tame.Level.Before

end
