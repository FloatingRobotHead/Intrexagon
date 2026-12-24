module

public import Intrexagon.ChordModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level.Peak
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark (p*w) (-D) 0,mark 0 0 1,mark 0 0 (-1),mark 1 0 1,mark (-w) (-H) 0,eye]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : H < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (sm : 0 < 1-2*p*w)
      (hd : 0 < D-H) (hh : 0 < H) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (1,w*(p+1),D-H,1+2*w,
          2,2*w,2*H,1-2*p*w,2*p*w) := by
      simp [minors,base,model,four,eye_areas,four_marks,pw.ne']
      repeat' apply And.intro
      all_goals ring
    apply test_expansion 1 eq <;> rw [one_mul] <;> positivity
  filter_upwards [((cp.const_mul 2).mul cw).eventually_lt_const (show 2*0*0 < (1:ℝ) by norm_num),
    cz.eventually_lt cd low,cz.eventually_const_lt high] with i l h e
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr l) (sub_pos.mpr h) e

end
end Tame.Level.Peak

end
