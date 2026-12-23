module

public import Intrexagon.Consequences.Tame.Statement
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace IndependentIntrexagon
open Real EuclideanGeometry
noncomputable section

-- A plane through Q,V,P omitting W, and one through Q,P omitting V.
lemma strictCorner {Q V W P : Space} (F G : Space →ₗ[ℝ] ℝ)
    (fv : F V = F Q) (fp : F P = F Q) (fw : F W ≠ F Q)
    (gp : G P = G Q) (gv : G V ≠ G Q) :
    ∠ V Q P < ∠ V Q W + ∠ W Q P := by
  refine lt_of_le_of_ne (angle_le_angle_add_angle _ _ _ _) ?_
  have ne : W - Q ≠ 0 := sub_ne_zero.mpr (fun e => fw (congrArg F e))
  intro eq
  rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff ne).mp
    (show InnerProductGeometry.angle (V-Q) (P-Q) =
      InnerProductGeometry.angle (V-Q) (W-Q) + InnerProductGeometry.angle (W-Q) (P-Q) from eq)
      with h|h
  · obtain ⟨_,r,hr,e⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    have d := congrArg G e
    rw [map_sub,map_smul,map_sub,gp,sub_self,smul_eq_mul] at d
    exact (mul_ne_zero hr.ne (sub_ne_zero.mpr gv)) d.symm
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp h
  have d := congrArg F e
  simp [map_add,map_sub,NNReal.smul_def,fv,fp] at d
  exact fw (sub_eq_zero.mp d.symm)

lemma quad (a b c d : Space) (h : b ≠ a) (k : d ≠ a) :
    ∠ d a b + ∠ a b c + ∠ b c d + ∠ c d a ≤ 2*π ∧
    (∠ b a d < ∠ b a c + ∠ c a d →
     ∠ d a b + ∠ a b c + ∠ b c d + ∠ c d a < 2*π) := by
  have t := angle_add_angle_add_angle_eq_pi c h
  have u := angle_add_angle_add_angle_eq_pi c k
  have v := angle_le_angle_add_angle c b a d
  have w := angle_le_angle_add_angle a b c d
  simp only [angle_comm] at *
  constructor
  · linarith
  intro z; linarith

def interiorSix (A U V W Z D : Space) :=
  ∠ A U V + ∠ U V W + ∠ V W Z + ∠ W Z D + ∠ Z D A + ∠ D A U

theorem angleBound {A U V W Z D a q p b : Space}
    (i : Sbtw ℝ A a U) (j : Sbtw ℝ U q V) (k : Sbtw ℝ W p Z) (l : Sbtw ℝ Z b D)
    (r : Sbtw ℝ a p q) (s : Sbtw ℝ p q b)
    (strict : ∠ V q p < ∠ V q W + ∠ W q p) :
    interiorSix A U V W Z D < 2*π := by
  have h₁ := angle_add_angle_add_angle_eq_pi q i.right_ne
  have h₂ := (quad q V W p j.right_ne s.left_ne).2 strict
  have h₃ := angle_add_angle_add_angle_eq_pi b k.right_ne
  have h₄ := (quad b D A a l.right_ne (r.trans_expand_left s).left_ne_right).1
  have e₁ := angle_add_angle_eq_pi_of_angle_eq_pi q i.angle₁₂₃_eq_pi
  have e₂ := angle_add_angle_eq_pi_of_angle_eq_pi p j.angle₁₂₃_eq_pi
  have e₃ := angle_add_angle_eq_pi_of_angle_eq_pi q k.angle₁₂₃_eq_pi
  have e₄ := angle_add_angle_eq_pi_of_angle_eq_pi p l.angle₁₂₃_eq_pi
  rw [i.symm.angle_eq_left,j.angle_eq_right] at h₁
  rw [j.symm.angle_eq_left,k.angle_eq_right] at h₂
  rw [k.symm.angle_eq_left,l.angle_eq_right] at h₃
  rw [l.symm.angle_eq_left,i.angle_eq_right] at h₄
  rw [r.symm.angle_eq_left U] at e₂
  rw [s.angle_eq_left Z] at e₃
  rw [(r.trans_expand_right s).angle_eq_left A] at e₁
  rw [(r.trans_expand_left s).symm.angle_eq_left D] at e₄
  unfold interiorSix
  simp only [angle_comm] at *
  linarith only [h₁,h₂,h₃,h₄,e₁,e₂,e₃,e₄]
end
end IndependentIntrexagon

end
