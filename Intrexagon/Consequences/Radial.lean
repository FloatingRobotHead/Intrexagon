module

public import Intrexagon.Consequences.Projection
public import Intrexagon.Consequences.Tame.Affine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Radial coordinate change from the geometry archive, expressed in Plane3. -/
open Set Real IndependentWeave
namespace IndependentIntrexagon.Direct
noncomputable section
def radxy (p : Plane3) := √(p 0 ^ 2 + p 1 ^ 2)
def clip (r : ℝ) := max 1 (min 3 r)
def restore (r : ℝ) := (13 - 3 / max (1/3) (min 3 r))/4
def k (t : ℝ) := 3/(t*(13-4*t))
def j (t : ℝ) := 4/(13-4*t)
def scale (a b : ℝ) (p : Plane3) : Plane3 := ![a*p 0,a*p 1,b*p 2]
lemma rs (a b : ℝ) (p : Plane3) (ha : 0 < a) : radxy (scale a b p) = a*radxy p := by
  change √((a*p 0)^2+(a*p 1)^2) = _
  rw [show (a*p 0)^2+(a*p 1)^2 = a^2*(p 0^2+p 1^2) by ring,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  rfl
lemma clipb (r : ℝ) : clip r ∈ Icc (1 : ℝ) 3 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
lemma rb (r : ℝ) : restore r ∈ Icc (1 : ℝ) 3 := by
  let a := max (1/3 : ℝ) (min 3 r)
  have l : 1/3 ≤ a := le_max_left _ _
  have h : a ≤ 3 := max_le (by norm_num) (min_le_left _ _)
  have p : 0 < a := by linarith
  change 1 ≤ (13-3/a)/4 ∧ (13-3/a)/4 ≤ 3
  have x : 3/a ≤ 9 := (div_le_iff₀ p).mpr (by linarith)
  have y : 1 ≤ 3/a := (le_div_iff₀ p).mpr (by linarith)
  constructor <;> linarith
lemma kp {t : ℝ} (h : t ∈ Icc (1:ℝ) 3) : 0 < k t ∧ 0 < j t := by
  have a : 0 < t := by linarith [h.1]
  have b : 0 < 13-4*t := by linarith [h.2]
  unfold k j
  constructor <;> positivity
lemma rc (r : ℝ) : restore (k (clip r)*r) = clip r := by
  rcases le_total r 1 with l|l
  · rw [show clip r = 1 by unfold clip; rw [max_eq_left (min_le_of_right_le l)]]
    unfold restore k
    rw [max_eq_left (min_le_of_right_le (by linarith : 3/(1*(13-4*1))*r ≤ 1/3))]
    norm_num
  rcases le_total 3 r with h|h
  · rw [show clip r = 3 by simp [clip,min_eq_left h]]
    unfold restore k
    rw [min_eq_left (by linarith : 3 ≤ 3/(3*(13-4*3))*r)]
    norm_num
  have d : 0 < 13-4*r := by linarith
  have p : 0 < r := by linarith
  rw [show clip r = r by simp [clip,min_eq_right h,max_eq_right l]]
  have e : k r*r = 3/(13-4*r) := by unfold k; field_simp
  have lo : 1/3 ≤ 3/(13-4*r) := (le_div_iff₀ d).mpr (by linarith)
  have hi : 3/(13-4*r) ≤ 3 := (div_le_iff₀ d).mpr (by linarith)
  unfold restore
  rw [e,min_eq_right hi,max_eq_right lo]
  field_simp; ring
lemma cr (r : ℝ) : clip ((k (restore r))⁻¹*r) = restore r := by
  rcases le_total r (1/3) with l|l
  · have e : restore r = 1 := by unfold restore; rw [max_eq_left (min_le_of_right_le l)]; norm_num
    rw [e]; unfold clip k
    exact max_eq_left (min_le_of_right_le (by linarith))
  rcases le_total 3 r with h|h
  · have e : restore r = 3 := by unfold restore; rw [min_eq_left h]; norm_num
    rw [e]; unfold clip k
    rw [min_eq_left (by linarith : 3 ≤ (3/(3*(13-4*3)))⁻¹*r)]
    norm_num
  have e : (k (restore r))⁻¹*r = restore r := by
    have p : 0 < r := by linarith
    unfold k restore
    rw [min_eq_right h,max_eq_right l,inv_div]
    field_simp; ring
  rw [e]; exact max_eq_right (by rw [min_eq_right (rb r).2]; exact (rb r).1) |>.trans (min_eq_right (rb r).2)

lemma cscale {f g : Plane3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => scale (f p) (g p) p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [scale] <;> fun_prop
lemma ckj {f : Plane3 → ℝ} (hf : Continuous f) (b : ∀ p, f p ∈ Icc (1:ℝ) 3) :
    Continuous (fun p => k (f p)) ∧ Continuous (fun p => j (f p)) := by
  have d : ∀ p, 13-4*f p ≠ 0 := fun p => by linarith [(b p).2]
  exact ⟨continuous_const.div (hf.mul (continuous_const.sub (continuous_const.mul hf)))
    (fun p => mul_ne_zero (by linarith [(b p).1]) (d p)),
    continuous_const.div (continuous_const.sub (continuous_const.mul hf)) d⟩

def radial : Plane3 ≃ₜ Plane3 where
  toFun p := scale (k (clip (radxy p))) (j (clip (radxy p))) p
  invFun p := scale (k (restore (radxy p)))⁻¹ (j (restore (radxy p)))⁻¹ p
  left_inv p := by
    obtain ⟨a,b⟩ := kp (clipb (radxy p))
    simp only [rs _ _ _ a,rc]
    funext i; fin_cases i <;> simp [scale,a.ne',b.ne']
  right_inv p := by
    obtain ⟨a,b⟩ := kp (rb (radxy p))
    simp only [rs _ _ _ (inv_pos.mpr a),cr]
    funext i; fin_cases i <;> simp [scale,a.ne',b.ne']
  continuous_toFun := by
    obtain ⟨a,b⟩ := ckj (f := fun p => clip (radxy p)) (by unfold clip radxy; fun_prop) (fun _ => clipb _)
    exact cscale a b
  continuous_invFun := by
    have c : Continuous (fun p => restore (radxy p)) := by
      unfold restore radxy
      have nz (p : Plane3) : max (1/3 : ℝ) (min 3 (√(p 0^2+p 1^2))) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      fun_prop (disch := exact nz)
    obtain ⟨a,b⟩ := ckj c (fun _ => rb _)
    exact cscale (a.inv₀ fun p => (kp (rb _)).1.ne') (b.inv₀ fun p => (kp (rb _)).2.ne')

def coord : Space ≃ₜ Plane3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph

end
