module

public import Intrexagon.PolyRound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

structure Hole where
  u : Plane
  r : ℝ
  pos : 0 < r
  room : ‖u‖ + r < 1

namespace Hole

variable (h : Hole) {s t : ℝ} {x y : Plane}

def size (t : ℝ) := 1 + (h.r - 1)*t
def hoop (t : ℝ) (x : Plane) := t • h.u + h.size t • x

theorem size_diff (s t : ℝ) : h.size s - h.size t = (t-s)*(1-h.r) := by
  rw [size,size,add_sub_add_left_eq_sub,← mul_sub,mul_comm,← neg_sub s t,neg_mul,← mul_neg,neg_sub]

theorem center_inside (b : t ≤ 1) : (1-t)*‖h.u‖ < h.size t := by
  have p : 0 < h.size 1 := by simpa [size] using h.pos
  exact (mul_le_mul_of_nonneg_left (lt_sub_iff_add_lt.mpr h.room).le (sub_nonneg.mpr b)).trans_lt
    ((h.size_diff t 1).symm.trans_lt (sub_lt_self _ p))

theorem size_pos (b : t ≤ 1) : 0 < h.size t :=
  (mul_nonneg (sub_nonneg.mpr b) (norm_nonneg _)).trans_lt (h.center_inside b)

theorem hoop_norm (a : x ∈ edge) (b : t ≤ 1) :
    ‖h.hoop t x - t • h.u‖ = h.size t := by
  rw [hoop,add_sub_cancel_left,norm_smul_of_nonneg (h.size_pos b).le,edge_iff.mp a,mul_one]

theorem hoop_shrinks (a : x ∈ edge) (b : t ≤ 1) (c : s < t) :
    ‖h.hoop t x - s • h.u‖ < h.size s := by
  rw [← sub_add_sub_cancel (h.hoop t x) (t • h.u) (s • h.u)]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [h.hoop_norm a b,← sub_smul,norm_smul_of_nonneg (sub_nonneg.mpr c.le)]
  rw [← lt_sub_iff_add_lt',h.size_diff]
  exact mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr h.room) (sub_pos.mpr c)

theorem hoop_inj (a : x ∈ edge) (b : y ∈ edge) (p : s ≤ 1) (q : t ≤ 1)
    (e : h.hoop s x = h.hoop t y) : s = t ∧ x = y := by
  rcases lt_trichotomy s t with l|rfl|l
  · have j := h.hoop_shrinks b q l
    rw [← e,h.hoop_norm a p] at j
    exact (lt_irrefl _ j).elim
  · exact ⟨rfl,(smul_right_inj (h.size_pos p).ne').mp (add_left_cancel e)⟩
  have j := h.hoop_shrinks a p l
  rw [e,h.hoop_norm b q] at j
  exact (lt_irrefl _ j).elim

theorem hoop_inner (a : x ∈ edge) (b : t ≤ 1) (c : 0 < t) :
    h.hoop t x ∈ inner := inner_iff.mpr (by simpa [size] using h.hoop_shrinks a b c)

theorem hoop_zero (x : Plane) : h.hoop 0 x = x := by simp [hoop,size]

theorem hoop_one (x : Plane) : h.hoop 1 x = h.u + h.r • x := by simp [hoop,size]

abbrev band := {x : Plane | 1/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
def layer (x : Plane) := 2*‖x‖ - 1
def ringMap (x : Plane) := h.hoop (layer x) (annDir x)

theorem ring_cont : Continuous h.ringMap := by
  have c : Continuous layer := by unfold layer; fun_prop
  unfold ringMap hoop size
  exact (c.smul continuous_const).add
    ((continuous_const.add (continuous_const.mul c)).smul annDir_cont)

theorem ring_outer (a : x ∈ edge) : h.ringMap x = h.u + h.r • x := by
  rw [ringMap,annDir_one (edge_iff.mp a),layer,edge_iff.mp a,
    show (2:ℝ)*1-1 = 1 by norm_num,h.hoop_one]

theorem ring_inner (a : ‖x‖ = 1/2) : h.ringMap x = (2:ℝ) • x := by
  rw [ringMap,annDir_half a,layer,a,show (2:ℝ)*(1/2)-1 = 0 by norm_num,h.hoop_zero]

theorem dir_edge (b : x ∈ band) : annDir x ∈ edge := edge_iff.mpr (annDir_norm b.1 b.2)

theorem layer_le (b : x ∈ band) : layer x ≤ 1 := by
  rw [layer,sub_le_iff_le_add,← two_mul]
  exact mul_le_mul_of_nonneg_left b.2 zero_le_two

theorem ring_in (b : x ∈ band) (c : 1/2 < ‖x‖) : h.ringMap x ∈ inner :=
  h.hoop_inner (dir_edge b) (layer_le b) (sub_pos.mpr ((div_lt_iff₀' zero_lt_two).mp c))

theorem ring_into : MapsTo h.ringMap band slab := by
  intro x b
  rcases b.1.eq_or_lt with t|t
  · rw [ringMap,layer,← t,show (2:ℝ)*(1/2)-1 = 0 by norm_num,h.hoop_zero]
    exact rim_subset_slab (dir_edge b)
  exact inner_slab (h.ring_in b t)

theorem ring_inj : InjOn h.ringMap band := by
  intro x a y b e
  obtain ⟨j,k⟩ := h.hoop_inj (dir_edge a) (dir_edge b) (layer_le a) (layer_le b) e
  exact annDir_inj (mul_left_cancel₀ two_ne_zero (sub_left_injective j)) k

theorem ring_miss (a : x ∈ band) : h.ringMap x ≠ h.u := by
  intro e
  have t := h.hoop_norm (dir_edge a) (layer_le a)
  change ‖h.ringMap x - layer x • h.u‖ = h.size (layer x) at t
  rw [e,← one_smul ℝ h.u,smul_smul,mul_one,← sub_smul,
    norm_smul_of_nonneg (sub_nonneg.mpr (layer_le a))] at t
  exact (h.center_inside (layer_le a)).ne t

theorem ring_cover (a : x ∈ slab) (b : h.r ≤ dist x h.u) : x ∈ h.ringMap '' band := by
  let g (s : ℝ) := ‖x - s • h.u‖ - h.size s
  have c : Continuous g := by unfold g size; fun_prop
  have l : g 0 ≤ 0 := by simpa [g,size] using (show ‖x‖ ≤ 1 from a)
  have u : 0 ≤ g 1 := by simpa [g,size,dist_eq_norm] using b
  obtain ⟨s,k,j⟩ := intermediate_value_Icc zero_le_one c.continuousOn ⟨l,u⟩
  have n : ‖x - s • h.u‖ = h.size s := sub_eq_zero.mp j
  let y := (h.size s)⁻¹ • (x - s • h.u)
  have p := h.size_pos k.2
  have w : ‖y‖ = 1 := by unfold y; rw [norm_smul_of_nonneg (inv_pos.mpr p).le,n,inv_mul_cancel₀ p.ne']
  have lo : (1:ℝ)/2 ≤ (s+1)/2 := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left k.1) zero_le_two
  have hi : (s+1)/2 ≤ 1 := (div_le_iff₀ zero_lt_two).mpr (by
    rw [one_mul,← one_add_one_eq_two]; exact add_le_add_left k.2 _)
  obtain ⟨t,e⟩ := Square.radial_spec (y := y) lo hi (edge_iff.mpr w)
  refine ⟨Square.radial ((s+1)/2) y,⟨t.symm ▸ lo,t.symm ▸ hi⟩,?_⟩
  rw [ringMap,layer,t,mul_div_cancel₀ _ two_ne_zero,add_sub_cancel_right,e,hoop]
  unfold y
  rw [smul_inv_smul₀ p.ne',add_sub_cancel]

end Hole
end
end Tame.Poly

end
