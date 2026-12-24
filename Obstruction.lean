module

public import Setup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology
namespace Weave
open Real
open scoped unitInterval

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
lemma angleDir {z : ℂ} (h : z ≠ 0) : E (angle z) = dir z := by
  unfold angle E
  rw [show ((↑(z.arg/(2*π)) : ℂ) * (2 * π * Complex.I)) = ↑z.arg * Complex.I by
    push_cast; field_simp [Real.pi_ne_zero]]
  exact (eq_div_iff (by simp [h])).2 (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I _)
lemma cdir {z : ℂ} (h : z ≠ 0) : ContinuousAt dir z :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm) (by simpa)
lemma branch {z : ℂ} (h : z ≠ 0) :
    ∃ f : ℂ → ℝ, ∀ᶠ y in 𝓝 z, ContinuousAt f y ∧ E (f y) = dir y := by
  have cg : Continuous (fun y : ℂ => y / z) := continuous_id.div_const _
  have good : z/z ∈ Complex.slitPlane := by rw [div_self h]; exact Complex.one_mem_slitPlane
  refine ⟨fun y => angle (y/z) + angle z,?_⟩
  filter_upwards [cg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds good)] with y hy
  have nz := (Complex.mem_slitPlane_iff_arg.mp hy).2
  refine ⟨(((Complex.continuousAt_arg hy).comp (f := fun y : ℂ => y / z) cg.continuousAt).div_const _).add continuousAt_const,?_⟩
  rw [plusE,angleDir nz,angleDir h]
  unfold dir
  rw [norm_div,Complex.ofReal_div]
  field_simp [h]

abbrev Sphere3 := {p : ℂ × ℂ // ‖p.1‖^2 + ‖p.2‖^2 = 25}
def W (p : Sphere3) := p.val.2 - (‖p.val.1‖ : ℂ)
def level (p : Sphere3) := p.val.2.re + 2*‖p.val.1‖
def knot : Set Sphere3 := {p | level p = 10 ∧ dir p.val.1 ^ 3 = dir (W p) ^ 2}
abbrev X := ↥(knotᶜ : Set Sphere3)
def coord (i : Bool) (x : X) := if i then W x.val else x.val.val.1
@[fun_prop] lemma cc (i : Bool) : Continuous (coord i) := by
  unfold coord W; split <;> fun_prop

def height (i : Bool) (x : X) := if i then 10 - level x.val else level x.val - 10
def region (i : Bool) (x : X) := 0 < height i x ∨
  (coord false x ≠ 0 ∧ coord true x ≠ 0 ∧ dir (coord false x)^3 ≠ dir (coord true x)^2)
lemma nz {i x} (h : 0 ≤ height i x) : coord i x ≠ 0 := by
  have d := x.val.property
  intro e
  cases i <;> simp [height,level,coord,W] at h e
  · rw [e,norm_zero] at d h
    nlinarith [Complex.re_le_norm x.val.val.2]
  rw [sub_eq_zero.mp e] at d h
  simp at d h
  nlinarith [norm_nonneg x.val.val.1]
lemma nonZ {i x} (h : region i x) : coord i x ≠ 0 := by
  rcases h with h|h
  · exact nz (le_of_lt h)
  cases i; exact h.1; exact h.2.1
lemma near {i x} (h : region i x) : ∀ᶠ y in 𝓝 x, region i y := by
  rcases h with h|⟨a,b,c⟩
  · have c : Continuous (height i) := by unfold height level; split <;> fun_prop
    exact (c.continuousAt.eventually (lt_mem_nhds h)).mono fun _ p => Or.inl p
  have ca := (cc false).continuousAt (x:=x)
  have cb := (cc true).continuousAt (x:=x)
  filter_upwards [ca.eventually_ne a,cb.eventually_ne b,
    ((((cdir a).comp ca).pow 3).ne_iff_eventually_ne (((cdir b).comp cb).pow 2)).mp c] with y u v w
  exact .inr ⟨u,v,w⟩
lemma regions (x : X) : ∃ i, region i x := by
  rcases lt_trichotomy (level x.val) 10 with h|h|h
  · exact ⟨true,.inl (sub_pos.mpr h)⟩
  · exact ⟨false,.inr ⟨nz (by simp [height,h]),nz (by simp [height,h]),fun e => x.property ⟨h,e⟩⟩⟩
  exact ⟨false,.inl (sub_pos.mpr h)⟩
lemma seam {x} (p : region false x) (q : region true x) {a b}
    (u : E a = dir (coord false x)) (v : E b = dir (coord true x)) :
    ∀ n : ℤ, 3*a-2*b ≠ n := by
  have ne : dir (coord false x)^3 ≠ dir (coord true x)^2 := by
    by_contra e
    simp [region,height,e] at p q
    exact (not_lt_of_ge p.le q)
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

abbrev P := Equiv.Perm (Fin 3)
def S : P := Equiv.swap 1 2
def R : P := Equiv.swap 0 1 * S
def step (i : Bool) := if i then R else S
def gate (n : ℤ) : P := R ^ n * S ^ n
lemma gate_shift (n i j : ℤ) :
    gate (n + 3*i - 2*j) * S ^ i = R ^ j * gate n := by
  have r : R ^ (3 : ℤ) = 1 := by norm_num [zpow_ofNat]; decide
  have s : S ^ (2 : ℤ) = 1 := by norm_num [zpow_ofNat]; decide
  have u : R ^ (n+3*i-2*j) = R^j * R^n := by
    rw [show n+3*i-2*j = j+n+3*(i-j) by ring,zpow_add,zpow_mul,r,one_zpow,mul_one,zpow_add]
  unfold gate
  rw [u,mul_assoc,← zpow_add S,show n+3*i-2*j+i = n+2*(2*i-j) by ring,
    zpow_add S,zpow_mul S,s,one_zpow,mul_one,mul_assoc]

def base (x : X) (i : Bool) := angle (coord i x)
def label (x : X) (i : Bool) (a : ℝ) : P :=
  step i ^ ⌊a - base x i⌋ *
    (if i then gate ⌊3 * base x false - 2 * base x true⌋ else 1)

lemma shift (x : X) (i : Bool) (a : ℝ) (n : ℤ) :
    label x i (a+n) = step i ^ n * label x i a := by
  unfold label
  rw [add_sub_right_comm,Int.floor_add_intCast,add_comm,zpow_add,mul_assoc]

lemma cross {x : X} {a b : ℝ} (p : region false x) (q : region true x)
    (u : E a = dir (coord false x)) (v : E b = dir (coord true x)) :
    label x true b = gate ⌊3*a-2*b⌋ * label x false a := by
  obtain ⟨i,rfl⟩ := turns (u.trans (angleDir (nonZ p)).symm)
  obtain ⟨j,rfl⟩ := turns (v.trans (angleDir (nonZ q)).symm)
  change label x true (base x true + ↑j) = gate ⌊3*(base x false+↑i)-2*(base x true+↑j)⌋ *
    label x false (base x false + ↑i)
  rw [shift,shift,show 3*(base x false+↑i)-2*(base x true+↑j) =
    3*base x false-2*base x true+↑(3*i-2*j : ℤ) by push_cast; ring,
    Int.floor_add_intCast,← add_sub_assoc]
  simp [label,step,gate_shift]

def valid (x : X) (i : Bool) (a : ℝ) := region i x ∧ E a = dir (coord i x)
lemma stable {Y : Type} [TopologicalSpace Y] {g : Y → X} {t : Y}
    {i j : Bool} {a b : Y → ℝ} (ca : ContinuousAt a t) (cb : ContinuousAt b t)
    (va : ∀ᶠ y in 𝓝 t, valid (g y) i (a y)) (vb : ∀ᶠ y in 𝓝 t, valid (g y) j (b y)) :
    ∀ᶠ y in 𝓝 t, label (g y) j (b y) * (label (g y) i (a y))⁻¹ =
      label (g t) j (b t) * (label (g t) i (a t))⁻¹ := by
  by_cases hij : i = j
  · subst j
    obtain ⟨n,h⟩ := turns (vb.self_of_nhds.2.trans va.self_of_nhds.2.symm)
    have ht : b t - a t ∈ Ioo ((n:ℝ)-1) (n+1) := ⟨by linarith,by linarith⟩
    filter_upwards [va,vb,(cb.sub ca).eventually (isOpen_Ioo.mem_nhds ht)] with y v w hy
    obtain ⟨m,e⟩ := turns (w.2.trans v.2.symm)
    have mn : n-1 < m ∧ m < n+1 := by
      simp only [Pi.sub_apply,e,add_sub_cancel_left] at hy
      exact_mod_cast (show (n:ℝ)-1 < m ∧ (m:ℝ) < n+1 from hy)
    have eq : m = n := by omega
    rw [e,h,eq,shift,shift,mul_inv_cancel_right,mul_inv_cancel_right]
  have diff {a b : Y → ℝ} (ca : ContinuousAt a t) (cb : ContinuousAt b t)
      (va : ∀ᶠ y in 𝓝 t, valid (g y) false (a y)) (vb : ∀ᶠ y in 𝓝 t, valid (g y) true (b y)) :
      ∀ᶠ y in 𝓝 t, label (g y) true (b y) * (label (g y) false (a y))⁻¹ =
        label (g t) true (b t) * (label (g t) false (a t))⁻¹ := by
    obtain ⟨p,u⟩ := va.self_of_nhds
    obtain ⟨q,v⟩ := vb.self_of_nhds
    have ct : ContinuousAt (fun y => 3*a y-2*b y) t := (ca.const_mul _).sub (cb.const_mul _)
    filter_upwards [va,vb,locallyFloor ct (seam p q u v)] with y r s h
    rw [cross p q u v,cross r.1 s.1 r.2 s.2,h,mul_inv_cancel_right,mul_inv_cancel_right]
  cases i <;> cases j <;> try contradiction
  · exact diff ca cb va vb
  · filter_upwards [diff cb ca vb va] with y e
    simpa using congrArg Inv.inv e

abbrev Chart := Bool × (X → ℝ)
def dom (i : Chart) := interior {x | valid x i.1 (i.2 x) ∧ ContinuousAt i.2 x}
lemma charts (x : X) : ∃ i, x ∈ dom i := by
  obtain ⟨i,h⟩ := regions x
  obtain ⟨f,hf⟩ := branch (nonZ h)
  refine ⟨(i,f ∘ coord i),mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [near h,(cc i).continuousAt.eventually hf] with y v e
  exact ⟨⟨v,e.2⟩,e.1.comp (cc i).continuousAt⟩

def L (i : Chart) (x : X) := label x i.1 (i.2 x)
lemma legalAt {i : Chart} {x : X} (h : x ∈ dom i) :
    ∀ᶠ y in 𝓝 x, valid y i.1 (i.2 y) :=
  Eventually.mono (mem_interior_iff_mem_nhds.mp h) fun _ e => e.1

def cover : FiberBundleCore Chart X (Fin 3) where
  baseSet := dom
  isOpen_baseSet _ := isOpen_interior
  indexAt x := (charts x).choose
  mem_baseSet_at x := (charts x).choose_spec
  coordChange i j x v := (L j x * (L i x)⁻¹) v
  coordChange_self := by intro i x _ v; rw [mul_inv_cancel]; rfl
  coordChange_comp := by
    intro i j k x _ v
    rw [← Equiv.Perm.mul_apply,mul_assoc,← mul_assoc (L j x)⁻¹,inv_mul_cancel,one_mul]
  continuousOn_coordChange := by
    intro i j p hp
    have eq : ∀ᶠ x in 𝓝 p.1, L j x * (L i x)⁻¹ = L j p.1 * (L i p.1)⁻¹ :=
      stable (g:=id) (interior_subset hp.1.1).2 (interior_subset hp.1.2).2
        (legalAt hp.1.1) (legalAt hp.1.2)
    apply ContinuousAt.continuousWithinAt
    apply ((continuous_of_discreteTopology (f := L j p.1 * (L i p.1)⁻¹)).comp continuous_snd).continuousAt.congr
    filter_upwards [continuousAt_fst.eventually eq] with q e using congrArg (· q.2) e.symm

lemma cov : IsCoveringMap cover.proj :=
  IsFiberBundle.isCoveringMap (F:=Fin 3) fun x =>
    ⟨cover.localTrivAt x,cover.mem_baseSet_at x⟩
def code (x : X) := L (cover.indexAt x) x
def sheet (x : X) (i : Bool) (a : ℝ) (v : Fin 3) : cover.TotalSpace :=
  ⟨x,(code x * (label x i a)⁻¹) v⟩
lemma trace {Y : Type} [TopologicalSpace Y] {g : Y → X} (cg : Continuous g)
    {i : Bool} {a : Y → ℝ} (ca : Continuous a) (h : ∀ y, valid (g y) i (a y)) (v : Fin 3) :
    Continuous fun y => sheet (g y) i (a y) v := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let j := cover.indexAt (g y)
  have d : g y ∈ dom j := cover.mem_baseSet_at _
  apply ((cover.localTriv j).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).2
  swap
  · exact cg.continuousAt (isOpen_interior.mem_nhds d)
  apply (cg.continuousAt.prodMk (continuousAt_const (y := (L j (g y) * (label (g y) i (a y))⁻¹) v))).congr
  filter_upwards [stable (g:=g) (b:=j.2 ∘ g) ca.continuousAt ((interior_subset d).2.comp cg.continuousAt)
    (Eventually.of_forall h) (cg.continuousAt.eventually (legalAt d))] with t e
  change (_,_) = (g t,(L j (g t) * (code (g t))⁻¹) ((code (g t) * (label (g t) i (a t))⁻¹) v))
  rw [← Equiv.Perm.mul_apply,mul_assoc,← mul_assoc (code (g t))⁻¹,inv_mul_cancel,one_mul]
  exact congrArg (fun f : P => (g t, f v)) e.symm

abbrev Fiber (x : X) := ↥(cover.proj ⁻¹' {x})
def raw (x : X) : Fin 3 ≃ Fiber x where
  toFun v := ⟨⟨x,v⟩,rfl⟩
  invFun y := y.val.snd
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨y,v⟩,(h : y = x)⟩; subst y; rfl
def ink (x : X) (i : Bool) (a : ℝ) := (code x * (label x i a)⁻¹).trans (raw x)

lemma run {x : X} {p : Path x x} {i : Bool} {a : I → ℝ} (ca : Continuous a)
    (h : ∀ t, valid (p t) i (a t)) (e : a 1 = a 0 + 1) (v : Fin 3) :
    cov.monodromy (.mk p) (ink x i (a 0) v) = ink x i (a 0) ((step i)⁻¹ v) := by
  let lift : C(I,cover.TotalSpace) := ⟨_,trace p.continuous ca h v⟩
  apply Subtype.ext
  rw [cov.monodromy_eq_apply_one (Γ:=lift) (γ:=p) rfl (by
    change sheet (p 0) i (a 0) v = sheet x i (a 0) v
    rw [p.source])]
  change sheet (p 1) i (a 1) v = sheet x i (a 0) _
  rw [p.target,e,← Int.cast_one (R:=ℝ)]
  unfold sheet
  rw [shift,zpow_one,mul_inv_rev,← mul_assoc,Equiv.Perm.mul_apply]

open Path.Homotopic

def Abel (Y : Type) [TopologicalSpace Y] :=
  ∀ (x : Y) (p q : Path x x), (p.trans q).Homotopic (q.trans p)

def axis (i : Bool) (a : ℝ) : X :=
  ⟨⟨if i then (0,5 * E a) else (4 * E a,3),by
    cases i <;> norm_num [norm_mul,unitE]⟩,by
    intro h
    have e := h.1
    cases i <;> norm_num [norm_mul,unitE,level] at e
    linarith [Complex.re_le_norm (E a),unitE a]⟩
lemma legal (i : Bool) (a : ℝ) : valid (axis i a) i a := by
  constructor
  · left; cases i <;> norm_num [height,level,axis,norm_mul,unitE]
    linarith [Complex.re_le_norm (E a),unitE a]
  cases i <;> norm_num [axis,W,dir,coord,norm_mul,unitE]

def circuit (i : Bool) (a : ℝ) : Path (axis i a) (axis i a) where
  toFun t := axis i (a+t)
  continuous_toFun := by cases i <;> unfold axis <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  source' := by simp
  target' := by
    have h : E 1 = 1 := by simpa using intE 1
    simp [axis,plusE,h]
lemma action (i : Bool) (a : ℝ) (v : Fin 3) :
    cov.monodromy (.mk (circuit i a)) (ink (axis i a) i a v) =
      ink (axis i a) i a ((step i)⁻¹ v) := by
  simpa using run (p:=circuit i a) (a:=fun t => a+t) (by fun_prop)
    (fun t => legal i _) (by simp) v

def meridian (t : I) : X :=
  let r := 4*(1-(t:ℝ))
  let s := √(25-r^2)
  have hr : 0 ≤ r := by unfold r; linarith [t.property.2]
  have hs : s^2 = 25-r^2 := Real.sq_sqrt (by
    have : r ≤ 4 := by unfold r; linarith [t.property.1]
    nlinarith)
  ⟨⟨(-↑r,↑s),by
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]; linarith⟩,by
    rintro ⟨h,e⟩
    simp [level,abs_of_nonneg hr] at h
    have k : r = 3 := by
      have : r ≤ 4 := by unfold r; linarith [t.property.1]
      nlinarith [congrArg (fun a : ℝ => a^2) (show s = 10 - 2*r by linarith)]
    have j : s = 4 := by linarith
    change dir (-(r:ℂ)) ^ 3 = dir ((s:ℂ) - (‖-(r:ℂ)‖ : ℂ)) ^ 2 at e
    norm_num [dir,k,j] at e⟩

def bridge : Path (axis false (1/2)) (axis true 0) where
  toFun := meridian
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    change Continuous (fun t : I => (-(↑(4*(1-(t:ℝ))) : ℂ), (↑(√(25-(4*(1-(t:ℝ)))^2)) : ℂ)))
    fun_prop
  source' := by
    have h : E (1/2) = -1 := by
      unfold E; push_cast
      rw [show (1:ℂ)/2*(2*π*Complex.I) = ↑π * Complex.I by ring,Complex.exp_pi_mul_I]
    norm_num [meridian,axis,h,show √(9:ℝ) = 3 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  target' := by norm_num [meridian,axis,show √(25:ℝ) = 5 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]

theorem twisted : ¬ Abel X := by
  intro ab
  let p := circuit false (1/2)
  let q := circuit true 0
  let b := Path.Homotopic.Quotient.mk bridge
  let u := ink (axis false (1/2)) false (1/2)
  let v := ink (axis true 0) true 0
  let M := cov.monodromy (Path.Homotopic.Quotient.mk p)
  let N := cov.monodromy (Path.Homotopic.Quotient.mk q)
  have fix : ∀ e, M e = e ↔ e = u 0 := by
    intro e
    obtain ⟨k,rfl⟩ := u.surjective e
    change cov.monodromy (.mk (circuit false (1/2))) (ink _ false (1/2) k) = _ ↔ _
    rw [action,u.injective.eq_iff,u.injective.eq_iff]
    fin_cases k <;> decide
  have free : ∀ e, N e ≠ e := by
    intro e
    obtain ⟨k,rfl⟩ := v.surjective e
    change cov.monodromy (.mk (circuit true 0)) (ink _ true 0 k) ≠ _
    rw [action,ne_eq,v.injective.eq_iff]
    fin_cases k <;> decide
  have eq := Path.Homotopic.Quotient.eq.mpr (ab _ p ((bridge.trans q).trans bridge.symm))
  have h := congrArg (fun z => cov.monodromy z (u 0)) eq
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,IsCoveringMap.monodromy_trans_apply] at h
  change cov.monodromy b.symm (N (cov.monodromy b (M (u 0)))) =
    M (cov.monodromy b.symm (N (cov.monodromy b (u 0)))) at h
  rw [(fix _).mpr rfl] at h
  apply free (cov.monodromy b (u 0))
  apply (cov.monodromy_bijective b.symm).1
  rw [(fix _).mp h.symm,← cov.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,cov.monodromy_refl]
  rfl

lemma commute {Y : Type} [TopologicalSpace Y] (x : Y) (m : C(Y × Y,Y))
    (l : ∀ y, m (x,y) = y) (r : ∀ y, m (y,x) = y) (p q : Path x x) :
    (p.trans q).Homotopic (q.trans p) := by
  let c := Path.refl x
  obtain ⟨F⟩ := (Path.Homotopic.trans_refl p).trans (Path.Homotopic.refl_trans p).symm
  obtain ⟨G⟩ := (Path.Homotopic.refl_trans q).trans (Path.Homotopic.trans_refl q).symm
  have h : ((p.prod c).trans (c.prod q)).Homotopic ((c.prod q).trans (p.prod c)) := by
    rw [Path.trans_prod_eq_prod_trans,Path.trans_prod_eq_prod_trans]
    exact ⟨⟨F.toHomotopy.prodMk G.toHomotopy,fun t u hu => Prod.ext (F.prop t u hu) (G.prop t u hu)⟩⟩
  have e := (l x).symm
  have h' := (h.map m).pathCast e e
  have a : ((p.prod c).map m.continuous).cast e e = p := by ext t; exact r _
  have b : ((c.prod q).map m.continuous).cast e e = q := by ext t; exact l _
  rwa [Path.map_trans,Path.map_trans,Path.cast_trans _ _ e e e,Path.cast_trans _ _ e e e,a,b] at h'

def rim : Set Sphere3 := {p | p.val.2 = 0}
abbrev Y := ↥(rimᶜ : Set Sphere3)
def z (x : Y) := x.val.val.1
def w (x : Y) := x.val.val.2
lemma wn (x : Y) : w x ≠ 0 := x.property
@[fun_prop] lemma cz : Continuous z := by unfold z; fun_prop
@[fun_prop] lemma cw : Continuous w := by unfold w; fun_prop

def retract (a b : ℂ) (h : b ≠ 0) : Y :=
  let d := ‖a‖^2+‖b‖^2
  have pos : 0 < d := by unfold d; positivity
  let k := 5 / √d
  have kp : 0 < k := by unfold k; positivity
  ⟨⟨(↑k*a,↑k*b),by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos kp,mul_pow]
    rw [← mul_add]
    change (5 / √d)^2*d = 25
    rw [div_pow,Real.sq_sqrt pos.le]
    field_simp; norm_num⟩,mul_ne_zero (by simpa using kp.ne') h⟩

lemma retr (x : Y) : retract (z x) (w x) (wn x) = x := by
  have e : ‖z x‖^2+‖w x‖^2 = 25 := x.val.property
  apply Subtype.ext; apply Subtype.ext
  simp [retract,e,show √(25:ℝ) = 5 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]; rfl

@[fun_prop] lemma cretract {Z : Type} [TopologicalSpace Z] {a b : Z → ℂ}
    (ha : Continuous a) (hb : Continuous b) (ne : ∀ z, b z ≠ 0) :
    Continuous (fun z => retract (a z) (b z) (ne z)) := by
  have k : Continuous (fun p => ((5 / √(‖a p‖^2+‖b p‖^2) : ℝ) : ℂ)) := by
    fun_prop (disch:=intro p; have := ne p; positivity)
  exact ((k.mul ha).prodMk (k.mul hb)).subtype_mk _ |>.subtype_mk _

def join (x : Y) : C(Y × Y,Y) where
  toFun p := retract (z p.1+z p.2-z x) (w p.1*w p.2/w x)
    (div_ne_zero (mul_ne_zero (wn _) (wn _)) (wn _))
  continuous_toFun := by fun_prop (disch := simp [wn])
lemma left (x y : Y) : join x (x,y) = y := by
  simp [join,add_comm (z x),mul_comm (w x),wn,retr]
lemma right (x y : Y) : join x (y,x) = y := by
  simp [join,wn,retr]
theorem different (e : X ≃ₜ Y) : False := by
  apply twisted
  intro x
  let m : C(X × X,X) := ⟨fun p => e.symm (join (e x) (e p.1,e p.2)),by fun_prop⟩
  exact commute x m (fun y => by simp [m,left]) (fun y => by simp [m,right])

abbrev Plane3 := Fin 3 → ℝ
instance compact : CompactSpace Sphere3 := by
  apply (isCompact_iff_compactSpace (s:={p : ℂ × ℂ | ‖p.1‖^2+‖p.2‖^2 = 25})).mp
  apply ((isCompact_closedBall (0:ℂ) 5).prod (isCompact_closedBall (0:ℂ) 5)).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  rintro ⟨a,b⟩ h
  change ‖a‖^2 + ‖b‖^2 = 25 at h
  simp only [mem_prod,Metric.mem_closedBall,dist_zero_right]
  constructor <;> nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖b‖]

def pole : Sphere3 := ⟨(0,5),by norm_num⟩
def gap (p : Sphere3) := 5 - p.val.2.re
lemma quad (p : Sphere3) :
    p.val.1.re^2+p.val.1.im^2+p.val.2.im^2+gap p ^ 2 = 10*gap p := by
  have h := p.property
  simp only [Complex.sq_norm,Complex.normSq_apply] at h
  unfold gap; linarith
lemma off {p : Sphere3} (h : p ≠ pole) : gap p ≠ 0 := by
  intro e
  have a := quad p
  rw [e] at a
  apply h; apply Subtype.ext; apply Prod.ext <;> apply Complex.ext
  all_goals simp [pole]; unfold gap at e
  all_goals nlinarith [sq_nonneg p.val.1.re,sq_nonneg p.val.1.im,sq_nonneg p.val.2.im]

def depth (p : Plane3) := 10/(p 0^2+p 1^2+p 2^2+1)
lemma depth_pos (p) : 0 < depth p := by unfold depth; positivity
def point (p : Plane3) : Sphere3 :=
  let d := depth p
  ⟨(⟨d*p 0,d*p 1⟩,⟨5-d,d*p 2⟩),by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    have eq : d*(p 0^2+p 1^2+p 2^2+1) = 10 := div_mul_cancel₀ _ (by positivity)
    linear_combination d * eq⟩
lemma chartGap (p) : gap (point p) = depth p := by simp [gap,point]
lemma misses (p) : point p ≠ pole := by
  intro e
  have h := chartGap p
  rw [e,show gap pole = 0 by simp [gap,pole]] at h
  exact (depth_pos p).ne h
def proj (p : Sphere3) : Plane3 := ![p.val.1.re/gap p,p.val.1.im/gap p,p.val.2.im/gap p]
lemma undo (p) : proj (point p) = p := by
  have n := (depth_pos p).ne'
  funext i; fin_cases i <;> simp [proj,chartGap] <;> simp [point,n]
lemma redo (p : Sphere3) (h : p ≠ pole) : point (proj p) = p := by
  have n := off h
  have eq : depth (proj p) = gap p := by
    simp [depth,proj]
    apply (div_eq_iff (by positivity)).mpr
    field_simp
    linarith [quad p]
  apply Subtype.ext; apply Prod.ext <;> apply Complex.ext
  all_goals simp only [point,eq]; try simp [proj]
  all_goals (try field_simp)
  simp [gap]

lemma cpoint : Continuous point := by
  have dc : Continuous depth := by unfold depth; fun_prop (disch:=intro; positivity)
  apply Continuous.subtype_mk
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

lemma emb : IsEmbedding point := by
  let U := {x : Sphere3 // x ≠ pole}
  let f : Plane3 → U := fun p => ⟨point p,misses p⟩
  let g : U → Plane3 := fun p => proj p.val
  have cg : Continuous g := by
    have d (p : U) := off p.property
    apply continuous_pi
    intro i
    fin_cases i <;> simp [g,proj] <;> apply Continuous.div _ _ d <;> (try unfold gap) <;> unfold U at * <;> fun_prop
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_leftInverse (f:=g) (g:=f) undo cg
    (cpoint.subtype_mk _))

def space : OnePoint Plane3 ≃ₜ Sphere3 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq pole point emb (by
    ext p
    exact ⟨by rintro ⟨a,rfl⟩; exact misses a,fun h => ⟨_,redo p h⟩⟩)

def cis (t : ℝ) := Complex.exp (↑t * Complex.I)
lemma size (t) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
lemma powers (t : ℝ) (n : ℕ) : cis (n*t) = cis t ^ n := by
  unfold cis
  rw [← Complex.exp_nat_mul]
  push_cast; ring_nf
lemma phase {a : ℂ} (h : ‖a‖ = 1) : cis a.arg = a := by
  simpa [h,cis] using Complex.norm_mul_exp_arg_mul_I a

def xy (p : Plane3) : ℂ := ⟨p 0,p 1⟩
def mer (p : Plane3) : ℂ := ⟨‖xy p‖-2,p 2⟩

lemma onKnot (p : Plane3) : point p ∈ knot ↔
    ‖mer p‖ = 1 ∧ dir (xy p) ^ 3 = mer p ^ 2 := by
  have d := depth_pos p
  have dz : (point p).val.1 = ↑(depth p) * xy p := by apply Complex.ext <;> simp [point,xy]
  have nr : ‖(point p).val.1‖ = depth p * ‖xy p‖ := by
    rw [dz,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d]
  have eq : depth p * (p 0^2+p 1^2+p 2^2+1) = 10 := div_mul_cancel₀ _ (by positivity)
  have sq : ‖xy p‖^2 = p 0^2+p 1^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp [xy,pow_two]
  have ms : ‖mer p‖^2 = (‖xy p‖-2)^2+p 2^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp [mer,pow_two]
  have key : depth p * (‖mer p‖^2-1) = 2*(10-level (point p)) := by
    unfold level; rw [nr,ms]
    change _ = 2*(10-(5-depth p+2*(depth p*‖xy p‖)))
    linear_combination eq + depth p * sq
  have sc (z : ℂ) : dir (↑(depth p) * z) = dir z := by
    simp only [dir,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d,Complex.ofReal_mul]
    rw [mul_div_mul_left _ _ (by exact_mod_cast d.ne')]
  change level (point p) = 10 ∧ _ ↔ _
  have h : level (point p) = 10 ↔ ‖mer p‖ = 1 := by
    rw [eq_comm]
    simpa [mul_eq_zero,d.ne',sub_eq_zero,sq_eq_one_iff,show ‖mer p‖ ≠ -1 by linarith [norm_nonneg (mer p)]] using
      congrArg (fun x => x = (0 : ℝ)) key.symm
  rw [h]
  refine and_congr_right fun e => ?_
  have l := h.mpr e
  unfold level at l; rw [nr] at l; simp only [point] at l
  have dw : W (point p) = ↑(depth p) * mer p := by
    unfold W; rw [nr]
    apply Complex.ext <;> simp [point,mer]; linarith
  rw [dz,dw,sc,sc]; simp [dir,e]

open Tame
def coord3 : Space ≃ₜ Plane3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph

lemma tor_set : (point ∘ coord3) '' torusTrefoil false = knot := by
  rw [torusTrefoil,← range_comp]
  have re (u) : (cis u).re = cos u := Complex.exp_ofReal_mul_I_re u
  have im (u) : (cis u).im = sin u := Complex.exp_ofReal_mul_I_im u
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    let r := 2 + cos (3*t)
    have h : 0 < r := by unfold r; linarith [neg_one_le_cos (3*t)]
    let v : Plane3 := ![r*cos (2*t),r*sin (2*t),sin (3*t)]
    have a : xy v = ↑r * cis (2*t) := by apply Complex.ext <;> simp [xy,v,re,im]
    have b : mer v = cis (3*t) := by
      unfold mer; rw [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,size]
      apply Complex.ext <;> simp [r,v,re,im]
    change point v ∈ knot
    rw [onKnot,a,b,size,dir,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,size]
    simp [h.ne',show cis (2*t) = cis t ^ 2 by simpa using powers t 2,
      show cis (3*t) = cis t ^ 3 by simpa using powers t 3,← pow_mul]
  intro h
  have hp : p ≠ pole := by rintro rfl; norm_num [knot,level,pole] at h
  obtain ⟨v,rfl⟩ := (show ∃ v, point v = p from ⟨_,redo p hp⟩)
  obtain ⟨l,e⟩ := (onKnot v).mp h
  let a := dir (xy v)
  let b := mer v
  change a^3 = b^2 at e
  have nz : xy v ≠ 0 := by
    intro h
    have n := congrArg norm e
    simp [a,dir,h,norm_pow,show ‖b‖ = 1 from l] at n
  have ha : ‖a‖ = 1 := by simp [a,dir,nz]
  have an : a ≠ 0 := by simp [a,dir,nz]
  let t := (b/a).arg
  have u : cis t = b/a := phase (by rw [norm_div,ha,l,div_one])
  have aa : cis (2*t) = a := by
    rw [show cis (2*t) = cis t ^ 2 by simpa using powers t 2,u,div_pow,← e]; field_simp
  have bb : cis (3*t) = b := by
    rw [show cis (3*t) = cis t ^ 3 by simpa using powers t 3,pow_succ,
      ← show cis (2*t) = cis t ^ 2 by simpa using powers t 2,aa,u]
    field_simp
  have z : (‖xy v‖ : ℂ) * a = xy v := by
    unfold a dir; exact mul_div_cancel₀ _ (by simp [nz])
  refine ⟨t,congrArg point ?_⟩
  change ![(2+cos (3*t))*cos (2*t),(2+cos (3*t))*sin (2*t),sin (3*t)] = v
  rw [← re,← re,← im,← im,aa,bb]
  funext i
  fin_cases i <;> simp [b,mer]
  · simpa [xy] using congrArg Complex.re z
  · simpa [xy] using congrArg Complex.im z

end Weave

namespace Tame.Direct
open Real

open Weave hiding coord

lemma rim_image : (point ∘ coord3) '' roundCircle = rim := by
  rw [roundCircle,← range_comp]
  ext p
  have ev (t : ℝ) : (point ![cos t,sin t,0]).val = (5*cis t,0) := by
    have d : depth ![cos t,sin t,0] = 5 := by norm_num [depth,Real.cos_sq_add_sin_sq]
    apply Prod.ext <;> apply Complex.ext <;>
      simp [point,d,cis,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  constructor
  · rintro ⟨t,rfl⟩
    exact congrArg Prod.snd (ev t)
  intro h
  change p.val.2 = 0 at h
  have a := p.property
  rw [h,norm_zero] at a
  have k : ‖p.val.1‖ = 5 := by nlinarith [norm_nonneg p.val.1]
  refine ⟨p.val.1.arg,Subtype.ext ((ev _).trans (Prod.ext ?_ h.symm))⟩
  simpa [k,cis] using Complex.norm_mul_exp_arg_mul_I p.val.1

theorem obstruction (m : Bool) : ¬ ∃ H : Space ≃ₜ Space, H '' torusTrefoil m = roundCircle := by
  rintro ⟨H,h⟩
  let flip : Plane3 ≃ₜ Plane3 := Homeomorph.piCongrRight fun i : Fin 3 =>
    if i = 2 ∧ m then Homeomorph.neg ℝ else Homeomorph.refl ℝ
  let F := coord3.trans (flip.trans coord3.symm)
  have e : F '' torusTrefoil false = torusTrefoil m := by
    rw [torusTrefoil,← range_comp,torusTrefoil]
    apply congrArg range
    funext t; ext i
    fin_cases i <;> cases m <;> rfl
  let G := coord3.symm.trans (F.trans (H.trans coord3))
  let B := space.symm.trans (G.onePointCongr.trans space)
  have eq : B '' knot = rim := by
    rw [← tor_set,← rim_image,← image_comp]
    have move : B ∘ (point ∘ coord3) = (point ∘ coord3) ∘ H ∘ F := by
      funext x
      change space (G.onePointCongr (space.symm (space (↑(coord3 x))))) = _
      rw [space.symm_apply_apply]
      change space (↑(G (coord3 x))) = space (↑(coord3 (H (F x))))
      simp [G]
    simp only [move,image_comp,e,h]
  exact different ((B.image knotᶜ).trans (Homeomorph.setCongr (by rw [B.image_compl,eq])))

end Tame.Direct
end

end
