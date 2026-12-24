module

public import Intrexagon.ChordModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level.After
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark 0 0 (-2*p*w),mark 0 0 1,mark w H 0,mark (p*w) (-D) 0,
    eye,mark 1 0 1]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : 0 < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (sm : 0 < 1-2*p*w)
      (hh : 0 < H) (lt : 0 < 1-p)
      (hd : 0 < D)
      (g : 0 < D-p*(2*D+H)) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (1,p*w*(1-2*p*w),p*w*(1+2*p*w),
          w*(1-p),(D+H),1,w*(1-p),
          w*((D-p*(2*D+H))+2*p*w*(D+H*p)),(1+2*p*w)*H) := by
      simp [minors,base,model,four,eye_areas,four_marks]
      repeat' apply And.intro
      all_goals ring
    apply test_expansion 1 eq <;> rw [one_mul] <;> positivity
  have g := (cp.mul ((cd.const_mul 2).add cz)).eventually_lt cd (by simpa using low)
  filter_upwards [((cp.const_mul 2).mul cw).eventually_lt_const (show 2*0*0 < (1:ℝ) by norm_num),
    cz.eventually_const_lt high,cp.eventually_lt_const zero_lt_one,cd.eventually_const_lt low,g]
    with i m v l r s
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr m) v (sub_pos.mpr l) r (sub_pos.mpr s)

end
end Tame.Level.After

end
