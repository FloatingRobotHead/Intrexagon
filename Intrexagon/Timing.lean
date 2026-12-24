module

public import Intrexagon.Detour

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function PL
noncomputable section
variable {A B : Set Strip} {u : Z} {d : Speed A B u}

structure Timing (d : Speed A B u) (s : Strip → ℝ) : Prop where
  cont : Continuous s
  unit : ∀ q, s q ∈ Icc (0:ℝ) 1
  vert : ∀ x y : Strip, x.2 = y.2 → d.M * dist (s x) (s y) ≤ dist x.1 y.1 / 2
  hor : ∀ x y : Strip, x.1 = y.1 → radius u y.2 * dist (s x) (s y) ≤ 8 * dist x.2 y.2

structure Realizes (h : Detour d) (s : Strip → ℝ) (F : Strip ≃ₜ Strip) : Prop where
  appr : Made F
  form : ∀ q, F (d.liftAt (q,s q)) = h.push (q,s q)
  onto : ∀ x, ∃ q, x = d.liftAt (q,s q)

variable {s : Strip → ℝ}

theorem Timing.vertical (a : Timing d s) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ q, F q = d.liftAt (q,s q) := by
  let b (q : Strip) := s q * d.v q.2
  have c : Continuous b := a.cont.mul (d.cont.comp continuous_snd)
  have bd (q) : |b q| ≤ d.M := by
    rw [abs_of_nonneg (show 0 ≤ b q from mul_nonneg (a.unit q).1 (d.nn q.2))]
    exact (mul_le_of_le_one_left (d.nn _) (a.unit q).2).trans (d.bd _)
  apply rising_map c bd
  intro x y e lt
  apply drift_lt lt
  have l := a.vert x y e
  unfold b
  rw [e,Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg (d.nn _),← Real.dist_eq]
  rw [mul_comm (dist _ _),mul_comm,← le_div_iff₀ zero_lt_two]
  exact (mul_le_mul_of_nonneg_right (d.bd y.2) dist_nonneg).trans l

theorem Timing.horizontal (a : Timing d s) (h : Detour d) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ q, F q = h.push (q,s q) := by
  have c : Continuous (fun q => h.w (q,s q)) := h.cont.comp (continuous_id.prodMk a.cont)
  apply horizontal_map c (fun q => h.bd (q,s q))
  intro x y e
  have l : 20 * dist (h.w (x,s x)) (h.w (y,s y)) ≤
      dist x y + radius u y.2 * dist (s x) (s y) := h.lip _ _
  rw [Prod.dist_eq (x := x),e,dist_self,max_eq_right dist_nonneg] at l
  replace l := l.trans (add_le_add le_rfl (a.hor x y e))
  rw [← one_add_mul] at l
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+8 by norm_num)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (1+8:ℝ)*2 ≤ 20) dist_nonneg).trans l

theorem Timing.realize (a : Timing d s) (h : Detour d) : ∃ F, Realizes h s F := by
  obtain ⟨G,g,k⟩ := a.vertical
  obtain ⟨H,b,m⟩ := a.horizontal h
  refine ⟨G.symm.trans H,g.symm.trans b,?_,?_⟩
  · intro q
    rw [← k,Homeomorph.trans_apply,G.symm_apply_apply,m]
  intro x
  exact ⟨G.symm x,by rw [← k,G.apply_symm_apply]⟩

theorem Realizes.travel {h : Detour d} {F : Strip ≃ₜ Strip} (f : Realizes h s F)
    {a : Strip} {r : ℝ} (e : s (d.fall a r) = r) : F a = h.travel a r := by
  have x := f.form (d.fall a r)
  rwa [e,d.lift_fall] at x

theorem push_fixed (h : Detour d) (q : Strip) {e : ℝ} (endpt : e ∉ Ioo (0:ℝ) 1) :
    h.push (q,e) = q := by
  rw [Detour.push,h.ends (q,e) endpt,add_zero]

end
end Tame.Flow

end
