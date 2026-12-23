module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Intrexagon.Consequences.Tame.Affine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Measure angles in turns. On the radius-five sphere the knot has radii 3 and 4.
On the overlap of the two regions, 3a − 2b cannot be an integer. -/

namespace IndependentWeave
open Real Set Filter Topology
noncomputable section
def E (a : ℝ) := Complex.exp ((a : ℂ) * (2 * π * Complex.I))
@[fun_prop] lemma cE : Continuous E := by unfold E; fun_prop
lemma unitE (a : ℝ) : ‖E a‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (a*(2*π)) using 3
  unfold E; congr 1; push_cast; ring
@[simp] lemma zeroE : E 0 = 1 := by simp [E]
@[simp] lemma intE (n : ℤ) : E n = 1 := by
  unfold E; push_cast; exact Complex.exp_int_mul_two_pi_mul_I n
lemma plusE (a b : ℝ) : E (a+b) = E a * E b := by simp [E,add_mul,Complex.exp_add]
lemma turns {a b : ℝ} (e : E a = E b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  refine ⟨n,Complex.ofReal_injective ?_⟩
  push_cast
  apply mul_right_cancel₀ (show (2 * (π : ℂ) * Complex.I) ≠ 0 by simp [Real.pi_ne_zero])
  rwa [add_mul]
def dir (z : ℂ) := z / (‖z‖ : ℂ)
def angle (z : ℂ) := z.arg / (2*π)
lemma polar (z : ℂ) : (‖z‖ : ℂ) * E (angle z) = z := by
  unfold angle E
  rw [show ((↑(z.arg/(2*π)) : ℂ) * (2 * π * Complex.I)) = ↑z.arg * Complex.I by
    push_cast; field_simp [Real.pi_ne_zero]]
  exact Complex.norm_mul_exp_arg_mul_I z
lemma angleDir {z : ℂ} (h : z ≠ 0) : E (angle z) = dir z := by
  exact (eq_div_iff (by simp [h])).2 (by rw [mul_comm]; exact polar z)
lemma cdir {z : ℂ} (h : z ≠ 0) : ContinuousAt dir z :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm) (by simpa)
lemma branch {z : ℂ} (h : z ≠ 0) :
    ∃ f : ℂ → ℝ, ∀ᶠ y in 𝓝 z, ContinuousAt f y ∧ E (f y) = dir y := by
  let u := dir z
  have un : ‖u‖ = 1 := by simp [u,dir,h]
  have nz : u ≠ 0 := by intro e; simp [e] at un
  let g (y : ℂ) := dir y / u
  have cg : ContinuousAt g z := (cdir h).div_const _
  have gz : g z = 1 := div_self nz
  refine ⟨fun y => angle (g y) + angle z,?_⟩
  filter_upwards [cg (Complex.isOpen_slitPlane.mem_nhds (by rw [gz]; exact Complex.one_mem_slitPlane)),
    isOpen_ne.mem_nhds h] with y hy ny
  change y ≠ 0 at ny
  change g y ∈ Complex.slitPlane at hy
  have ug : ‖g y‖ = 1 := by simp [g,un,dir,ny]
  have gy : g y ≠ 0 := by intro e; simp [e] at ug
  refine ⟨((Complex.continuousAt_arg hy).comp ((cdir ny).div_const u) |>.div_const _).add
    continuousAt_const,?_⟩
  rw [plusE,angleDir h,angleDir gy,show dir (g y) = g y by simp [dir,ug]]
  exact div_mul_cancel₀ _ nz

abbrev Sphere3 := {p : ℂ × ℂ // ‖p.1‖^2 + ‖p.2‖^2 = 25}
def knot : Set Sphere3 := {p | ‖p.val.1‖ = 3 ∧ dir p.val.1 ^ 3 = dir p.val.2 ^ 2}
abbrev X := ↥(knotᶜ : Set Sphere3)
def coord (i : Bool) (x : X) := if i then x.val.val.2 else x.val.val.1
@[fun_prop] lemma cc (i : Bool) : Continuous (coord i) := by
  unfold coord; split <;> fun_prop

def strong (i : Bool) (x : X) := (if i then 4 else 3) < ‖coord i x‖
def region (i : Bool) (x : X) := strong i x ∨
  (coord false x ≠ 0 ∧ coord true x ≠ 0 ∧ dir (coord false x)^3 ≠ dir (coord true x)^2)
lemma nonZ {i x} (h : region i x) : coord i x ≠ 0 := by
  rcases h with h|h
  · apply norm_pos_iff.mp; exact lt_trans (by split <;> norm_num) h
  cases i; exact h.1; exact h.2.1
lemma near {i x} (h : region i x) : ∀ᶠ y in 𝓝 x, region i y := by
  rcases h with h|⟨a,b,c⟩
  · exact ((cc i).norm.continuousAt.eventually (lt_mem_nhds h)).mono fun _ p => Or.inl p
  have ca := (cc false).continuousAt (x:=x)
  have cb := (cc true).continuousAt (x:=x)
  filter_upwards [ca.eventually (isOpen_ne.mem_nhds a),cb.eventually (isOpen_ne.mem_nhds b),
    ((((cdir a).comp ca).pow 3).sub (((cdir b).comp cb).pow 2)).eventually_ne (sub_ne_zero.mpr c)] with y u v w
  exact .inr ⟨u,v,sub_ne_zero.mp w⟩
lemma dims (x : X) : ‖coord false x‖^2 + ‖coord true x‖^2 = 25 := x.val.property
lemma regions (x : X) : ∃ i, region i x := by
  rcases lt_trichotomy ‖coord false x‖ 3 with h|h|h
  · refine ⟨true,.inl ?_⟩
    change (4 : ℝ) < ‖coord true x‖
    nlinarith [dims x,norm_nonneg (coord true x),norm_nonneg (coord false x)]
  · refine ⟨false,.inr ⟨norm_pos_iff.mp (by linarith),norm_pos_iff.mp ?_,fun e => x.property ⟨h,e⟩⟩⟩
    nlinarith [dims x,norm_nonneg (coord true x)]
  exact ⟨false,.inl h⟩
lemma seam {x} (p : region false x) (q : region true x) {a b}
    (u : E a = dir (coord false x)) (v : E b = dir (coord true x)) :
    ∀ n : ℤ, 3*a-2*b ≠ n := by
  have ne : dir (coord false x)^3 ≠ dir (coord true x)^2 := by
    rcases p with p|p; swap; exact p.2.2
    rcases q with q|q; swap; exact q.2.2
    change 3 < ‖coord false x‖ at p
    change 4 < ‖coord true x‖ at q
    nlinarith [dims x]
  intro n h
  apply ne
  rw [← u,← v,show E a ^ 3 = E (3*a) by rw [show 3*a = a+a+a by ring,plusE,plusE];ring,
    show E b ^ 2 = E (2*b) by rw [two_mul,plusE];ring,show 3*a = 2*b+n by linarith,
    plusE,intE,mul_one]

lemma locallyFloor {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} {x : Y}
    (cf : ContinuousAt f x) (h : ∀ n : ℤ, f x ≠ n) :
    ∀ᶠ y in 𝓝 x, ⌊f y⌋ = ⌊f x⌋ := by
  have l := (Int.floor_le (f x)).lt_of_ne (h _).symm
  filter_upwards [cf.eventually (Ioo_mem_nhds l (Int.lt_floor_add_one _))] with y hy
  exact Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩
end
end IndependentWeave

end
