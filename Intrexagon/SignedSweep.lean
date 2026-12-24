module

public import Intrexagon.ThinSlide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

def blocked (A : Set Strip) (E : Set Event) (x : Strip) := x ∈ closure A ∨ (x,0) ∈ closure E

variable {G : Strip ≃ₜ Strip} {δ a : ℝ} {x y : Strip} {A B : Set Strip} {E F : Set Event}

theorem surviving (p : 0 < δ) (ha : a ∈ Ioc (0:ℝ) 1) (l : y.2.2 ≤ x.2.2)
    (m : x ∈ B) (n : y ∈ A)
    (eq : (scaled (stepY G δ A B E F) a x).2 = (scaled (stepY G δ A B E F) a y).2) :
    x.2 = y.2 ∧ blocked A E x ∧ blocked B F y := by
  let s := stepY G δ A B E F
  have i : 0 ≤ s x := by
    unfold s
    rw [stepY,amplitude_zero m,sub_zero]
    exact div_nonneg (amplitude_nn _ _ _ _ _) (by norm_num)
  have j : s y ≤ 0 := by
    unfold s
    rw [stepY,amplitude_zero n,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (amplitude_nn _ _ _ _ _)) (by norm_num)
  have h : x.2.2 + a * s x = y.2.2 + a * s y := (Prod.mk.inj eq).2
  have lo := (le_add_of_nonneg_right (mul_nonneg ha.1.le i) : x.2.2 ≤ x.2.2 + a * s x)
  have hi := (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.1.le j) :
    y.2.2 + a * s y ≤ y.2.2)
  refine ⟨Prod.ext (Prod.mk.inj eq).1 (le_antisymm ((lo.trans_eq h).trans hi) l),?_,?_⟩
  · by_contra f
    replace f := not_or.mp f
    have w : 0 < s x := stepY_rise G.continuous p f.1 m f.2 _
    exact (lt_add_of_pos_right x.2.2 (mul_pos ha.1 w)).not_ge (h.trans_le (hi.trans l))
  by_contra f
  replace f := not_or.mp f
  have w : s y < 0 := stepY_fall G.continuous p n f.1 f.2 _
  exact (add_lt_of_neg_right y.2.2 (mul_neg_of_pos_of_neg ha.1 w)).not_ge ((l.trans lo).trans_eq h)

theorem LowerBy.chart {k f : ℝ → Strip} {I : Set ℝ} (s : LowerBy k f I) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ EqOn (G ∘ k) f I ∧
      (∀ x, (G x).2 = x.2) ∧ ∀ x y, x.2 = y.2 → ((G x).1 ≤ (G y).1 ↔ x.1 ≤ y.1) := by
  obtain ⟨r,c,b⟩ := s
  obtain ⟨G,ap,e⟩ := fiber_map (fun _ => 1) (-r) continuous_const c.neg (fun _ => one_pos)
  have a (x) : G x = (x.1 - r x.2,x.2) := by rw [e,one_mul,Pi.neg_apply,sub_eq_add_neg]
  exact ⟨G,ap,fun _ m => (a _).trans (b _ m).symm,fun x => by rw [a],
    fun x y h => by simp only [a,h,sub_le_sub_iff_right]⟩

end
end Tame.Flow

end
