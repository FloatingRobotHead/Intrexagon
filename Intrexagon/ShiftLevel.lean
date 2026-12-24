module

public import Intrexagon.StraightScope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

def layer (J : Camera) (k : ℝ) : Camera := ⟨J.L,J.X,J.Y - k • J.L⟩
def level (J : Camera) (K : Knot) (p k : ℝ) := signal (layer J k) K p

variable {J : Camera} {K : Knot} {p i a c k : ℝ} {U : Pt}

theorem level_apply (J : Camera) (K : Knot) (p k i : ℝ) :
    level J K p k i = J.Y (ray K p i) - k * J.L (ray K p i) := by
  simp [level,signal,layer]

theorem front.vertical (h : front J K p i) (k : ℝ) :
    alt J K p i * level J K p k i = (proj J K p i).2 - k := by
  rw [level_apply,mul_sub,mul_left_comm _ k]
  have e : alt J K p i * J.L (ray K p i) = 1 := inv_mul_cancel₀ (ne_of_gt h)
  rw [e,mul_one]
  rfl

theorem front.level_iff (h : front J K p i) : level J K p k i = 0 ↔ (proj J K p i).2 = k :=
  by
    conv_rhs => rw [← sub_eq_zero,← h.vertical,mul_eq_zero,or_iff_right h.pos.ne']

theorem front.layer_proj (h : front J K p i) (k : ℝ) :
    proj (layer J k) K p i = proj J K p i - (0,k) :=
  Prod.ext (sub_zero _).symm (h.vertical k)

theorem front.mark (h : front J K p i) (e : (proj J K p i).2 = k) :
    AtPlane (layer J k) K p i (proj J K p i).1 (alt J K p i) :=
  ⟨h.pos,inv_mul_cancel₀ (ne_of_gt h),rfl,h.level_iff.mpr e⟩

theorem Lateral.layer (h : Lateral J K p) (k : ℝ) : Lateral (Chord.layer J k) K p := by
  refine ⟨h.side,?_,h.turns⟩
  filter_upwards [h.side,h.flat] with u e f
  change level J K p k u = 0
  rw [level_apply,e,show J.Y (ray K p u) = 0 from f,mul_zero,sub_zero]

theorem Aim.lower (h : Aim (layer J k) K p a c U) (ha : front J K p a)
    (hc : front J K p c) : Aim J K p a c U := by
  obtain ⟨v,u,w,ε,G,cv,cu,cw,ce,cg,step⟩ := h
  refine ⟨v,u,w,ε,G,cv,cu,cw,ce,cg,?_⟩
  filter_upwards [step,(ha.near cv cu).1,(hc.near cv cw).1] with n s a' c'
  obtain ⟨pos,eq⟩ := s
  rw [a'.layer_proj,c'.layer_proj] at eq
  refine ⟨pos,?_⟩
  rw [sub_add_eq_add_sub,sub_left_inj] at eq
  exact eq

theorem Lateral.fixed (h : Lateral J K p) (f : Frozen J K p)
    (ha : front J K p a) (hc : front J K p c)
    (same : proj J K p a = proj J K p c) (ne : alt J K p a ≠ alt J K p c)
    (height : (proj J K p c).2 = k)
    (sign : Allowed (level J K p k) a c U.2) : Fixed J K p a c U := by
  have m := ha.mark (same ▸ height : (proj J K p a).2 = k)
  rw [same] at m
  exact f _ _ _ ha hc (((h.layer k).scope.available m (hc.mark height) ne sign).lower ha hc)

end
end Tame.Chord

end
