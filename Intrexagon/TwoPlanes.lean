module

public import Intrexagon.Window

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Filter Topology Ray
noncomputable section

def RegularAt (K : Knot) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (H : Space ≃ₜ Space) (a b : ℝ),
    a < t ∧ t < b ∧ b < a+1 ∧
    (∀ y, ‖H y‖ ≤ 1 → dist y (K.curve t) < ε) ∧
    (∀ u ∈ Ico a (a+1),
      (‖H (K.curve u)‖ < 1 ↔ a < u ∧ u < b) ∧
      (‖H (K.curve u)‖ ≤ 1 ↔ u ≤ b))

structure Separates (K : Knot) (t : ℝ) (L : Form) : Prop where
  sides : ∃ δ : ℝ, 0 < δ ∧
    (∀ u ∈ Ioo (t-δ) t, height K t L u ≤ 0) ∧
    (∀ u ∈ Ioo t (t+δ), 0 ≤ height K t L u)
  left : ∃ᶠ u in 𝓝[<] t, height K t L u < 0
  right : ∃ᶠ u in 𝓝[>] t, 0 < height K t L u

def Above (K : Knot) (t p u : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ray K t u = r • ray K t p

def Below (K : Knot) (t p u : ℝ) : Prop :=
  ∃ r : ℝ, r < 0 ∧ ray K t u = r • ray K t p

def Returns (K : Knot) (t p : ℝ) : Prop :=
  ((∃ᶠ u in 𝓝[<] t, Below K t p u) ∧ (∃ᶠ u in 𝓝[>] t, Below K t p u)) ∨
  ((∃ᶠ u in 𝓝[<] t, Below K t p u) ∧ (∃ᶠ u in 𝓝[<] t, Above K t p u)) ∨
  ((∃ᶠ u in 𝓝[>] t, Below K t p u) ∧ (∃ᶠ u in 𝓝[>] t, Above K t p u))

def Planar (K : Knot) (t : ℝ) (I : Set ℝ) : Prop :=
  ∃ L : Form, L ≠ 0 ∧ ∀ u ∈ I, height K t L u = 0

variable {K : Knot} {t p u : ℝ} {L : Form} {I J : Set ℝ}

theorem Above.pos (h : Above K t p u) (pos : 0 < height K t L p) :
    0 < height K t L u := by
  obtain ⟨r,pr,e⟩ := h
  unfold height
  rw [e,map_smul,smul_eq_mul]
  exact mul_pos pr pos

theorem Below.neg (h : Below K t p u) (pos : 0 < height K t L p) :
    height K t L u < 0 := by
  obtain ⟨r,pr,e⟩ := h
  unfold height
  rw [e,map_smul,smul_eq_mul]
  exact mul_neg_of_neg_of_pos pr pos

theorem Separates.no_returns (s : Separates K t L) (pos : 0 < height K t L p) :
    ¬ Returns K t p := by
  obtain ⟨δ,pd,l,r⟩ := s.sides
  have noL : ¬ ∃ᶠ u in 𝓝[<] t, Above K t p u := by
    intro hit
    obtain ⟨v,hv,a⟩ := frequently_iff.mp hit (Ioo_mem_nhdsLT (sub_lt_self t pd))
    exact (a.pos pos).not_ge (l _ hv)
  have noR : ¬ ∃ᶠ u in 𝓝[>] t, Below K t p u := by
    intro hit
    obtain ⟨v,hv,a⟩ := frequently_iff.mp hit (Ioo_mem_nhdsGT (lt_add_of_pos_right t pd))
    exact (a.neg pos).not_ge (r _ hv)
  rintro (⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩)
  · exact noR h
  · exact noL h
  · exact noR h

theorem Separates.outside (s : Separates K t L) :
    ∃ I : Set ℝ, Window K t I ∧ ∀ u ∈ I, 0 < height K t L u := by
  obtain ⟨x,hx,pos⟩ := frequently_iff.mp s.right (Ioo_mem_nhdsGT (lt_add_one t))
  exact window_of_height hx pos

theorem two_planes (K : Knot) (t : ℝ)
    (all : ∀ I : Set ℝ, Window K t I →
        (∃ L : Form, Separates K t L) ∧ ∃ p ∈ I, Returns K t p) : False := by
  obtain ⟨I,w⟩ := first_window K t
  obtain ⟨⟨L,s⟩,_⟩ := all I w
  obtain ⟨J,v,hJ⟩ := s.outside
  obtain ⟨_,p,hp,ret⟩ := all J v
  exact s.no_returns (hJ p hp) ret

end
end Tame.View

end
