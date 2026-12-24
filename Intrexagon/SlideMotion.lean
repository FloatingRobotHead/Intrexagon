module

public import Intrexagon.SlideRadius

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

def slideY (s : Strip → ℝ) (x : Strip) : Strip := (x.1,x.2.1,x.2.2 + s x)

variable {G : Strip ≃ₜ Strip} {δ : ℝ} {s : Strip → ℝ} {A B : Set Strip} {E F : Set Event}
  {x y : Strip} {a : ℝ}

theorem slideY_near (w : ∀ x, |s x| < spaceFor G δ x) (x) :
    dist (G (slideY s x)) (G x) < δ := by
  apply spaceFor_dist
  rw [slideY,show x = (x.1,x.2.1,x.2.2) from rfl,dist_prod_same_left,dist_prod_same_left,
    Real.dist_eq,add_sub_cancel_left]
  exact w x

theorem realize_slide (g : Made G) (w : ∀ x, |s x| < spaceFor G δ x)
    (l : ∀ x y, 2 * dist (s x) (s y) ≤ dist x y) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ ∀ x, M (G x) = G (slideY s x) := by
  have c : Continuous s := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
    intro x y
    simp only [NNReal.coe_one,one_mul]
    exact (le_mul_of_one_le_left dist_nonneg one_le_two).trans (l x y)
  have b (x) : |s x| ≤ 1 := (w x).le.trans (buffer_le _ _)
  have inc (x y : Strip) (h : x.1 = y.1) (e : x.2.1 = y.2.1) (lt : x.2.2 < y.2.2) :
      x.2.2 + s x < y.2.2 + s y := by
    apply drift_lt lt
    simpa only [Prod.dist_eq (x := x),Prod.dist_eq (x := x.2),h,e,dist_self,
      max_eq_right dist_nonneg] using l x y
  obtain ⟨H,p,z⟩ := horizontal_y c b inc
  let M := G.symm.trans (H.trans G)
  have m (x) : M (G x) = G (slideY s x) := by
    rw [show M = _ from rfl,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,
      Homeomorph.trans_apply,z]
    rfl
  refine ⟨M,g.symm.trans (p.trans g),?_,m⟩
  intro y
  obtain ⟨x,rfl⟩ := G.surjective y
  rw [m]
  exact slideY_near w x

theorem scaled_slide (g : Made G) (pos : 0 < δ)
    (A B : Set Strip) (E F : Set Event) (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧
      ∀ x, M (G x) = G (slideY (fun y => a * stepY G δ A B E F y) x) := by
  apply realize_slide g
  · intro x
    rw [abs_mul,abs_of_pos ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (stepY_size G.continuous pos _ _ _ _ _)
  intro x y
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ha.1]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ha.2)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by rw [← Real.dist_eq]; exact stepY_lip _ _ _ _ _ _ _ _)

end
end Tame.Flow

end
