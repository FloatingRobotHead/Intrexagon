module

public import Intrexagon.Camera
public import Intrexagon.OpenCrossing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Placed Matrix Minor Sight
noncomputable section

def front (J : Camera) (K : Knot) (p i : ℝ) := 0 < J.L (ray K p i)
def alt (J : Camera) (K : Knot) (p i : ℝ) := (J.L (ray K p i))⁻¹
def proj (J : Camera) (K : Knot) (p i : ℝ) : Pt :=
  (alt J K p i * J.X (ray K p i),alt J K p i * J.Y (ray K p i))

variable {J : Camera} {K : Knot} {p i a b x c d : ℝ}

theorem front.pos (h : front J K p i) : 0 < alt J K p i := inv_pos.mpr h

theorem front.near (h : front J K p i) {ι : Type} {l : Filter ι} {v u : ι → ℝ}
    (cv : Tendsto v l (𝓝 p)) (cu : Tendsto u l (𝓝 i)) :
    (∀ᶠ n in l, front J K (v n) (u n)) ∧
    Tendsto (fun n => alt J K (v n) (u n)) l (𝓝 (alt J K p i)) ∧
    Tendsto (fun n => proj J K (v n) (u n)) l (𝓝 (proj J K p i)) := by
  have cr : Tendsto (fun n => ray K (v n) (u n)) l (𝓝 (ray K p i)) :=
    ((K.continuous.tendsto i).comp cu).sub ((K.continuous.tendsto p).comp cv)
  have cl := (J.L.continuous.tendsto _).comp cr
  have cz := cl.inv₀ (show J.L (ray K p i) ≠ 0 from ne_of_gt h)
  exact ⟨cl.eventually (lt_mem_nhds h),cz,
    (cz.mul ((J.X.continuous.tendsto _).comp cr)).prodMk_nhds
    (cz.mul ((J.Y.continuous.tendsto _).comp cr))⟩

theorem front.view (h : front J K p i) : J.stretch 0 (alt J K p i,
    alt J K p i • ray K p i) = row (proj J K p i) (alt J K p i) := by
  have ne : J.L (ray K p i) ≠ 0 := ne_of_gt h
  simp [J.stretch_apply,scale,row,proj,mark,alt,ne]

theorem projective_six (ab : a < b) (bx : b < x) (xc : x < c)
    (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ha : front J K p a) (hb : front J K p b) (hx : front J K p x)
    (hc : front J K p c) (hd : front J K p d) {U : Pt} {ε : ℝ}
    (eq : proj J K p a = proj J K p c + ε • U)
    (test : Test (model (proj J K p b) (proj J K p x) (proj J K p c)
      (proj J K p d) U (alt J K p a) (alt J K p b) (alt J K p x)
      (alt J K p c) (alt J K p d) ε)) : Six K a b x c d p := by
  let w := ![alt J K p a,alt J K p b,alt J K p x,alt J K p c,alt J K p d,1]
  refine ⟨ab,bx,xc,cd,dp,pa,test.projective (K.curve p) (J.stretch 0) w ?_ ?_⟩
  · intro j
    fin_cases j
    · exact ha.pos
    · exact hb.pos
    · exact hx.pos
    · exact hc.pos
    · exact hd.pos
    exact one_pos
  intro j
  fin_cases j
  · unfold model
    rw [← eq]
    exact ha.view.symm
  · exact hb.view.symm
  · exact hx.view.symm
  · exact hc.view.symm
  · exact hd.view.symm
  simp [w,model,J.view]

end
end Tame.Chord

end
