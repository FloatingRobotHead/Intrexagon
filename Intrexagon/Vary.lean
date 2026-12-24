module

public import Intrexagon.Generic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Horizontal Set Filter Topology
noncomputable section

def reframe (J : Camera) (s r : ℝ) : Camera :=
  ⟨J.L, s • (J.X - r • J.L), J.Y⟩

def through (J : Camera) (K : Knot) (p x : ℝ) : Line :=
  (x,J.X (K.curve p) - x*J.L (K.curve p))

def signed (J : Camera) (K : Knot) (p x u : ℝ) :=
  J.X (ray K p u) - x*J.L (ray K p u)

def change (x s r : ℝ) := s * (x-r)

variable {J : Camera} {K : Knot} {s r p x z t u : ℝ} {S : Set ℝ}

theorem through_apply (J : Camera) (K : Knot) (p x u : ℝ) :
    value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) u = signed J K p x u := by
  simp [through,value,signed,ray]
  ring

theorem frame_signed (J : Camera) (K : Knot) (p x s r u : ℝ) :
    signed (reframe J s r) K p (change x s r) u = s * signed J K p x u := by
  simp [signed,reframe,change]
  ring

theorem reframed (h : AtPlane J K p t x z) (s r : ℝ) :
    AtPlane (reframe J s r) K p t (change x s r) z := by
  refine ⟨h.height,h.denom,?_,h.level⟩
  simp [reframe,change]
  rw [mul_left_comm,mul_sub,h.horiz,mul_left_comm z,h.denom,mul_one]

theorem positive (h : AtPlane J K p t x z) : 0 < J.L (ray K p t) :=
  pos_of_mul_pos_right (h.denom.symm ▸ (one_pos : (0:ℝ) < 1)) h.height.le

theorem on_line (h : AtPlane J K p t x z) : signed J K p x t = 0 := by
  unfold signed
  rw [← h.horiz,mul_right_comm z, h.denom,one_mul,sub_self]

def planeSites (J : Camera) (K : Knot) (p u : ℝ) : Pt :=
  ((J.L (ray K p u))⁻¹ * J.X (ray K p u), (J.L (ray K p u))⁻¹)

theorem lim_planeSites (h : AtPlane J K p t x z) :
    Tendsto (planeSites J K p) (𝓝 t) (𝓝 (x,z)) := by
  have a : Continuous (ray K p) := K.continuous.sub continuous_const
  have l := (J.L.continuous.comp a).tendsto t
  have v := l.inv₀ (positive h).ne'
  have eq : (J.L (ray K p t))⁻¹ = z := by
    exact (eq_inv_of_mul_eq_one_left h.denom).symm
  simp only [Function.comp_apply] at v
  rw [eq] at v
  have hor := v.mul ((J.X.continuous.comp a).tendsto t)
  simp only [Function.comp_apply] at hor
  rw [h.horiz] at hor
  exact hor.prodMk_nhds v

theorem site (h : signal J K p u = 0) (pos : 0 < J.L (ray K p u)) :
    AtPlane J K p u (planeSites J K p u).1 (planeSites J K p u).2 :=
  ⟨inv_pos.mpr pos,inv_mul_cancel₀ pos.ne',rfl,h⟩

theorem mobility (h : AtPlane J K p t x z)
    (flat : ∀ i ∈ S, signal J K p i = 0)
    (a : ∃ᶠ i in 𝓝 t, i ∈ S ∧ signed J K p x i < 0)
    (b : ∃ᶠ i in 𝓝 t, i ∈ S ∧ 0 < signed J K p x i) :
    Movable (sites J K p S) (x,z) := by
  have near : ∀ᶠ i in 𝓝 t, 0 < J.L (ray K p i) :=
    ((J.L.continuous.comp (K.continuous.sub (continuous_const (y := K.curve p)))).tendsto
      t).eventually (lt_mem_nhds (positive h))
  constructor
  · rw [frequently_iff]
    intro U hu
    obtain ⟨i,⟨iu,ip⟩,is,neg⟩ :=
      frequently_iff.mp a (inter_mem (lim_planeSites h hu) near)
    refine ⟨_,iu,⟨i,is,site (flat i is) ip⟩,?_⟩
    simp only [planeSites,← div_eq_inv_mul]
    exact (div_lt_iff₀ ip).mpr (sub_neg.mp neg)
  · rw [frequently_iff]
    intro U hu
    obtain ⟨i,⟨iu,ip⟩,is,pos⟩ :=
      frequently_iff.mp b (inter_mem (lim_planeSites h hu) near)
    refine ⟨_,iu,⟨i,is,site (flat i is) ip⟩,?_⟩
    simp only [planeSites,← div_eq_inv_mul]
    exact (lt_div_iff₀ ip).mpr (sub_pos.mp pos)

theorem Varies.moves (h : AtPlane J K p t x z) (flat : ∀ i ∈ S, signal J K p i = 0)
    (m : Varies (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) S t)
    (ns : s ≠ 0) (r : ℝ) :
    Movable (sites (reframe J s r) K p S) (change x s r,z) := by
  simp only [Varies,through_apply] at m
  apply mobility (reframed h s r) flat
  · simp only [frame_signed]
    rcases ns.lt_or_gt with n|q
    · exact m.2.mono fun _ i => ⟨i.1,mul_neg_of_neg_of_pos n i.2⟩
    · exact m.1.mono fun _ i => ⟨i.1,mul_neg_of_pos_of_neg q i.2⟩
  · simp only [frame_signed]
    rcases ns.lt_or_gt with n|q
    · exact m.1.mono fun _ i => ⟨i.1,mul_pos_of_neg_of_neg n i.2⟩
    · exact m.2.mono fun _ i => ⟨i.1,mul_pos q i.2⟩

end
end Tame.Support

end
