module

public import Intrexagon.ChordModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level.Hinge
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark 0 0 (p*w),mark 0 0 (-2*w),mark 1 0 2,
    mark (-p*w) H 0,mark w (-D) 0,eye]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : 0 < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (hh : 0 < H-D*p)
      (hd : 0 < D-w*H) (posD : 0 < D) (sm : 0 < 1-p*w) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (2*w^2*(p+1),p*w^2*(p+1),w^2*(p+2)*(H-D*p),
          2*w*(p+1),2*w*(p+1+p*w),2*w^2,
          2*w*((D-w*H)+p*D*(1+w)),p*w*(1-p*w),w*(p+2)) := by
      simp [minors,base,model,four,eye_areas,four_marks]
      repeat' apply And.intro
      all_goals ring
    apply test_expansion 1 eq <;> rw [one_mul] <;> positivity
  filter_upwards [(cd.mul cp).eventually_lt cz (by simpa using high),
    (cw.mul cz).eventually_lt cd (by simpa using low),cd.eventually_const_lt low,
    (cp.mul cw).eventually_lt_const (show 0*0 < (1:ℝ) by norm_num)] with i b c d e
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr b) (sub_pos.mpr c) d (sub_pos.mpr e)

end
end Tame.Level.Hinge

end
