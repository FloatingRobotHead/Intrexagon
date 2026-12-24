module

public import Intrexagon.Strict
public import Intrexagon.Signs
public import Tame.ImageSpan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model Minor
noncomputable section
variable {p b d : ℝ} {v w : Point}

def ModelCertificate (p : ℝ) (v w : Point) : Prop :=
  Certified (fun r => modelSpaceVertex p v w (cyclicIndex r))

theorem ordered_certificate (hb : 0 < b) (hd : 0 < d)
    (h : Ordered (changed p b d v w)) :
    ModelCertificate p v w := by
  have normalize (i : Fin 6) :
      (changed p b d v w i).1 = (changed p 1 1 v w i).1 / b ∧
      (changed p b d v w i).2 = (changed p 1 1 v w i).2 / d := by
    have base (x s : ℝ) : x / s = x / 1 / s := by rw [div_one]
    have half (x s : ℝ) : x / (2 * s) = x / (2 * 1) / s := by
      rw [mul_one,div_mul_eq_div_div]
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨⟨base _ _, (zero_div _).symm⟩, ⟨half _ _, half _ _⟩, ⟨base _ _, base _ _⟩,
      ⟨base _ _, base _ _⟩, ⟨half _ _, half _ _⟩, ⟨(zero_div _).symm, base _ _⟩⟩
  have h : Ordered (changed p 1 1 v w) := by
    intro i j lt
    have g := h i j lt
    rw [(normalize i).1,(normalize i).2,(normalize j).1,(normalize j).2,div_mul_div_comm,div_mul_div_comm,
      ←sub_div] at g
    simpa only [zero_mul] using (lt_div_iff₀ (mul_pos hb hd)).mp g
  let R := ordinary (fun r => modelSpaceVertex p v w (cyclicIndex r))
  let c := changed p 1 1 v w

  have row (q : Point) :
      let r := changed p 1 1 q q
      affineRow (toSpace q) =
        (-(r 1).1) • R 1 + (r 2).1 • R 4 + (r 3).1 • R 3 - (r 4).1 • R 0 := by
    intro r
    let x := modelSpaceVertex p q q
    have coord (g : Space →ᵃ[ℝ] ℝ) :
        g (toSpace q) = -(r 1).1 * g (x 1) + (r 2).1 * g (x 2) +
          (r 3).1 * g (x 3) - (r 4).1 * g (x 4) := by
      have e := (affine_kernel (p := p) (v := q) (w := q) one_ne_zero one_ne_zero g).1
      change Model.row (fun i => (r i).1) (fun i => g (x i)) = 0 at e
      have a : (r 0).1 = 1 := div_one _
      have b : (r 5).1 = 0 := rfl
      rw [Model.row, a, b, one_mul, zero_mul, add_zero] at e
      exact (sub_eq_zero.mp e).symm
    apply funext
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    have xyz (i : Fin 3) := coord (EuclideanSpace.projₗ i : Space →ₗ[ℝ] ℝ).toAffineMap
    exact ⟨coord (AffineMap.const ℝ Space 1), xyz 0, xyz 1, xyz 2⟩
  have rel : Expresses R (c 1).1 (c 2).1 (c 3).1 (c 4).1
      (c 1).2 (c 2).2 (c 3).2 (c 4).2 := ⟨row v,row w⟩
  obtain ⟨hl,he,hf,hh,hs,ht,hq,ha,hsf,hth,_⟩ := rel.values
  have n : m R 0 1 3 4 ≠ 0 := by
    rw [four]
    change volume ![1,0,0,1] ![1,0,0,-1] ![1,1,-p,0] ![1,1,1-p,0] ≠ 0
    simp [volume,triple]
    ring_nf
    norm_num
  have ok {x : ℝ} (hx : 0 < x) : 0 < m R 0 1 3 4 * (x * m R 0 1 3 4) := by
    rw [mul_left_comm]
    exact mul_pos hx (mul_self_pos.mpr n)
  left
  refine test_expansion (m R 0 1 3 4) ?_ (ok (h 0 4 (by decide))) (ok (h 0 1 (by decide)))
    (ok (h 0 5 (by decide))) (ok (h 1 4 (by decide))) (ok (h 2 4 (by decide)))
    (ok (h 3 4 (by decide))) (ok (h 4 5 (by decide))) (ok (h 1 2 (by decide))) (ok (h 2 3 (by decide)))
  have left : changed p 1 1 v w 0 = (1,0) := by simp [changed]
  have right : changed p 1 1 v w 5 = (0,1) := by simp [changed]
  simp only [minors,Prod.mk.injEq,left,right,one_mul,zero_mul,mul_one,mul_zero,sub_zero]
  exact ⟨hl,he,rfl,hs,ht,hq,ha,hsf,hth⟩

theorem model_certificate (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) : ModelCertificate p v w := by
  exact ordered_certificate hb hd sec.ordered

end
end Tame.Lift

end
