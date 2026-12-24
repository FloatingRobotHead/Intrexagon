module

public import Intrexagon.Timing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section
variable {A B : Set Strip} {u : Z} {d : Speed A B u} {e : ℝ} {b : Z → ℝ}

def Edge (e : ℝ) := e = 0 ∨ e = 1

theorem Edge.unit (h : Edge e) : e ∈ Icc (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp
theorem Edge.out (h : Edge e) : e ∉ Ioo (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp

structure Profile (u : Z) (e : ℝ) (b : Z → ℝ) : Prop where
  edge : Edge e
  cont : Continuous b
  unit : ∀ p, b p ∈ Icc (0:ℝ) 1
  lip : ∀ p q, radius u q * dist (b p) (b q) ≤ 6 * dist p q
  near : ∃ a > 0, ∀ p, b p ≠ e → a ≤ dist p u

def mix (e r t : ℝ) := e + r * (t-e)
def stage (e : ℝ) (b : Z → ℝ) (r : ℝ) (p : Z) := mix e r (b p)
def clock (e : ℝ) (b : Z → ℝ) (r : ℝ) (x : Strip) := stage e b r x.2

theorem mix_unit {x y r : ℝ} (a : x ∈ Icc (0:ℝ) 1) (c : y ∈ Icc (0:ℝ) 1)
    (m : r ∈ Icc (0:ℝ) 1) : mix x r y ∈ Icc (0:ℝ) 1 := by
  simpa [AffineMap.lineMap_apply,mix,add_comm] using (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).lineMap_mem a c m

theorem mix_gap {x y : ℝ} (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1)
    (r s : ℝ) : dist (mix x r y) (mix x s y) ≤ dist r s := by
  rw [mix,mix,dist_add_left,Real.dist_eq,← sub_mul,abs_mul,Real.dist_eq]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ a.1).trans b.2,(sub_le_self _ b.1).trans a.2⟩

theorem mix_change (x y z : ℝ) {r : ℝ} (m : r ∈ Icc (0:ℝ) 1) :
    dist (mix x r y) (mix x r z) ≤ dist y z := by
  rw [mix,mix,dist_add_left,Real.dist_eq,← mul_sub,abs_mul,sub_sub_sub_cancel_right,
    Real.dist_eq,abs_of_nonneg m.1]
  exact mul_le_of_le_one_left (abs_nonneg _) m.2

theorem mix_small (r s : ℝ) {a : ℝ} (m : a ∈ Icc (0:ℝ) 1) :
    dist r (mix r a s) ≤ dist r s := by
  simpa only [mix,sub_self,mul_zero,add_zero] using mix_change r r s m

variable (d) in
theorem Profile.timing (h : Profile u e b) {c : Strip → ℝ} (cc : Continuous c)
    (m : ∀ q, c q ∈ Icc (0:ℝ) 1)
    (lip : ∀ x y, (2*d.M+1) * dist (c x) (c y) ≤ dist x y) :
    Timing d (fun q => stage e b (c q) q.2) := by
  have k (x y) : dist (c x) (c y) ≤ dist x y :=
    (le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_left (mul_nonneg zero_le_two d.pos.le))).trans (lip x y)
  refine ⟨continuous_const.add (cc.mul ((h.cont.comp continuous_snd).sub continuous_const)),
    fun q => mix_unit h.edge.unit (h.unit _) (m q),?_,?_⟩
  · intro x y a
    rw [stage,stage,a]
    have le := lip x y
    rw [Prod.dist_eq (x := x),a,dist_self,max_eq_left dist_nonneg] at le
    apply (mul_le_mul_of_nonneg_left (mix_gap h.edge.unit (h.unit y.2) (c x) (c y)) d.pos.le).trans
    rw [le_div_iff₀ zero_lt_two,mul_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans le
  intro x y a
  have w := k x y
  rw [Prod.dist_eq (x := x),a,dist_self,max_eq_right dist_nonneg] at w
  have l : dist (stage e b (c x) x.2) (stage e b (c y) y.2) ≤
      dist x.2 y.2 + dist (b x.2) (b y.2) :=
    (dist_triangle _ (stage e b (c y) x.2) _).trans
      (add_le_add ((mix_gap h.edge.unit (h.unit x.2) _ _).trans w)
        (mix_change _ _ _ (m y)))
  apply (mul_le_mul_of_nonneg_left l (radius_nn u y.2)).trans
  have r := mul_le_of_le_one_left (dist_nonneg (x := x.2) (y := y.2)) (radius_bd u y.2)
  rw [mul_add]
  exact (add_le_add r (h.lip x.2 y.2)).trans
    (by rw [← one_add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

theorem Profile.clock (h : Profile u e b) (d : Speed A B u) {r : ℝ}
    (m : r ∈ Icc (0:ℝ) 1) : Timing d (clock e b r) :=
  h.timing d continuous_const (fun _ => m) (by intro x y; simp)

def switch (e : ℝ) (b : Z → ℝ) (r s : ℝ) (τ : Strip → ℝ) (x : Strip) :=
  stage e b (mix r (τ x) s) x.2

structure Gate (τ : Strip → ℝ) (k : ℝ) : Prop where
  pos : 0 < k
  cont : Continuous τ
  unit : ∀ x, τ x ∈ Icc (0:ℝ) 1
  lip : ∀ x y, k * dist (τ x) (τ y) ≤ dist x y

theorem Profile.switch (h : Profile u e b) {τ : Strip → ℝ} {k r s : ℝ}
    (g : Gate τ k) (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (close : (2*d.M+1) * dist r s ≤ k) : Timing d (switch e b r s τ) := by
  apply h.timing d (c := fun x => mix r (τ x) s)
    (continuous_const.add (g.cont.mul continuous_const))
    (fun x => mix_unit hr hs (g.unit x))
  intro x y
  rw [mix,mix,dist_add_left,Real.dist_eq,← sub_mul,abs_mul,← Real.dist_eq,← Real.dist_eq,
    dist_comm s r,mul_comm (dist (τ x) _),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right close dist_nonneg).trans (g.lip x y)

theorem Profile.stage_cont (h : Profile u e b) :
    Continuous (fun x : ℝ × Z => stage e b x.1 x.2) :=
  continuous_const.add (continuous_fst.mul ((h.cont.comp continuous_snd).sub continuous_const))

end
end Tame.Flow

end
