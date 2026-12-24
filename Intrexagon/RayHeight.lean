module

public import Intrexagon.SingleSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def Lower (J : Camera) (K : Knot) (p x z i : ℝ) :=
  ∃ y < z, AtPlane J K p i x y

def Higher (J : Camera) (K : Knot) (p x z i : ℝ) :=
  ∃ y > z, AtPlane J K p i x y

variable {J : Camera} {K : Knot} {p t x z i y r : ℝ}

theorem aligned (f : Faithful J) (m : AtPlane J K p t x z) (n : AtPlane J K p i x y) :
    y • ray K p i = z • ray K p t := by
  apply sub_eq_zero.mp
  apply f
  · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,n.denom,m.denom,sub_self]
  · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,n.horiz,m.horiz,sub_self]
  · rw [map_sub,map_smul,map_smul,show J.Y (ray K p i) = 0 from n.level,
      show J.Y (ray K p t) = 0 from m.level,smul_zero,smul_zero,sub_self]

theorem ray_ratio (f : Faithful J) (m : AtPlane J K p t x z) (n : AtPlane J K p i x y) :
    View.ray K t i = ((y-z)/y) • View.ray K t p := by
  have eq := aligned f m n
  have hi : View.ray K t i = ray K p i - ray K p t := Horizontal.change_origin K p t i
  have hp : View.ray K t p = -ray K p t := by simp [View.ray,ray]
  apply (smul_right_inj n.height.ne').mp
  rw [hi,hp,smul_sub,eq,smul_smul,mul_div_cancel₀ _ n.height.ne',sub_smul,smul_neg,smul_neg]
  abel

theorem Lower.below (a : Lower J K p x z i) (f : Faithful J) (m : AtPlane J K p t x z) :
    View.Below K t p i := by
  obtain ⟨y,lt,n⟩ := a
  exact ⟨_,div_neg_of_neg_of_pos (sub_neg.mpr lt) n.height,ray_ratio f m n⟩

theorem Higher.above (a : Higher J K p x z i) (f : Faithful J) (m : AtPlane J K p t x z) :
    View.Above K t p i := by
  obtain ⟨y,lt,n⟩ := a
  exact ⟨_,div_pos (sub_pos.mpr lt) n.height,ray_ratio f m n⟩

theorem mark_of_ray (m : AtPlane J K p t x z) (pos : 0 < J.L (ray K p i))
    (eq : View.ray K t i = r • View.ray K t p) :
    0 < 1-r ∧ AtPlane J K p i x (z/(1-r)) := by
  have e : ray K p i = (1-r) • ray K p t := by
    rw [sub_smul,one_smul]
    have a : ray K p i = View.ray K t i + ray K p t := by
      unfold View.ray ray
      abel
    rw [a,eq,show View.ray K t p = -ray K p t by simp [View.ray,ray],smul_neg,sub_eq_add_neg,
      add_comm]
  rw [e,map_smul,smul_eq_mul] at pos
  have live := pos_of_mul_pos_left pos (positive m).le
  refine ⟨live,div_pos m.height live,?_,?_,?_⟩
  · rw [e,map_smul,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ live.ne',m.denom]
  · rw [e,map_smul,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ live.ne',m.horiz]
  change J.Y (ray K p i) = 0
  rw [e,map_smul,show J.Y (ray K p t) = 0 from m.level,smul_zero]

theorem lower_iff (f : Faithful J) (m : AtPlane J K p t x z) (pos : 0 < J.L (ray K p i)) :
    Lower J K p x z i ↔ View.Below K t p i := by
  refine ⟨fun a => a.below f m,?_⟩
  rintro ⟨r,neg,eq⟩
  obtain ⟨live,n⟩ := mark_of_ray m pos eq
  refine ⟨_,(div_lt_iff₀ live).mpr ?_,n⟩
  linarith only [mul_neg_of_pos_of_neg m.height neg]

theorem higher_iff (f : Faithful J) (m : AtPlane J K p t x z) (pos : 0 < J.L (ray K p i)) :
    Higher J K p x z i ↔ View.Above K t p i := by
  refine ⟨fun a => a.above f m,?_⟩
  rintro ⟨r,h,eq⟩
  obtain ⟨live,n⟩ := mark_of_ray m pos eq
  refine ⟨_,(lt_div_iff₀ live).mpr ?_,n⟩
  linarith only [mul_pos m.height h]

def MateReturns (J : Camera) (K : Knot) (p t x z : ℝ) :=
  ((∃ᶠ i in 𝓝[<] t, Lower J K p x z i) ∧ (∃ᶠ i in 𝓝[>] t, Lower J K p x z i)) ∨
  ((∃ᶠ i in 𝓝[<] t, Lower J K p x z i) ∧ (∃ᶠ i in 𝓝[<] t, Higher J K p x z i)) ∨
  ((∃ᶠ i in 𝓝[>] t, Lower J K p x z i) ∧ (∃ᶠ i in 𝓝[>] t, Higher J K p x z i))

theorem returns_iff (f : Faithful J) (m : AtPlane J K p t x z) :
    MateReturns J K p t x z ↔ View.Returns K t p := by
  have l (s : Set ℝ) : (∃ᶠ i in 𝓝[s] t, Lower J K p x z i) ↔
      ∃ᶠ i in 𝓝[s] t, View.Below K t p i :=
    ⟨fun h => h.mono (fun _ a => a.below f m),
      fun h => (h.and_eventually (site_pos m |>.filter_mono nhdsWithin_le_nhds)).mono
        (fun _ q => (lower_iff f m q.2).mpr q.1)⟩
  have h (s : Set ℝ) : (∃ᶠ i in 𝓝[s] t, Higher J K p x z i) ↔
      ∃ᶠ i in 𝓝[s] t, View.Above K t p i :=
    ⟨fun h => h.mono (fun _ a => a.above f m),
      fun h => (h.and_eventually (site_pos m |>.filter_mono nhdsWithin_le_nhds)).mono
        (fun _ q => (higher_iff f m q.2).mpr q.1)⟩
  simp only [MateReturns,View.Returns,l,h]

end
end Tame.Level

end
