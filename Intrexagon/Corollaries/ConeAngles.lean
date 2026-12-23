module

public import Intrexagon.Corollaries.MonoMotion
public import Intrexagon.MainTheorem


/-!
# Strict curvature and hull constructions

This module collects the following parts of the argument:
- StrictAngle
- Cuts
- OrderExtension
- TorusObstruction
- Signs
- Ear
- Move
- Heights
- Removal
- Limit
- Alternation
- CutGeometry
- Minors
- Arbitrary
- HexAngles
- ConeAngles
-/

/-! ## Strict Angle -/

section
-- BEGIN ORIGINAL: StrictAngle


@[expose] public section
namespace Tame.Curvature
open InnerProductGeometry Real
lemma strict_angle {r i j : Space} (F G : Form)
    (fr : F r=0) (fj : F j=0) (fi : F i≠0) (gr : G r=0) (gj : G j≠0) :
    angle r j < angle r i + angle i j := by
  have iz : i≠0 := by intro e; exact fi (by rw [e,map_zero])
  refine (angle_le_angle_add_angle _ _ _).lt_of_ne ?_
  intro eq
  rcases (angle_eq_angle_add_angle_iff iz).mp eq with pi|mem
  · obtain ⟨_,c,_,e⟩ := angle_eq_pi_iff.mp pi
    exact gj (by rw [e,map_smul,gr,smul_zero])
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp mem
  have f := congrArg F e
  exact fi (by simpa only [map_add,NNReal.smul_def,map_smul,fr,fj,smul_zero,zero_add] using f.symm)
end Tame.Curvature
-- END ORIGINAL: StrictAngle
end
end

/-! ## Cuts -/

section
-- BEGIN ORIGINAL: Cuts


@[expose] public section
/-! Four cuts witnessed by samples on the parameter circle.
If one pair is weak, the other pair must be strict. A zero between
two strict samples on the same side accounts for a glancing contact. -/
namespace Tame.Hull
open Set
def Wave (a b c d : ℝ) : Prop :=
  (0 < a ∧ b ≤ 0 ∧ 0 < c ∧ d ≤ 0) ∨
  (0 ≤ a ∧ b < 0 ∧ 0 ≤ c ∧ d < 0) ∨
  (a < 0 ∧ 0 ≤ b ∧ c < 0 ∧ 0 ≤ d) ∨
  (a ≤ 0 ∧ 0 < b ∧ c ≤ 0 ∧ 0 < d)

def FourCuts (K : Knot) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
    Wave (H (K.curve a)-s) (H (K.curve b)-s) (H (K.curve c)-s) (H (K.curve d)-s)

def secondHull (K : Knot) : Set Space :=
  {x | ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → FourCuts K H (H x)}

def Good (h : Fin 6 → ℝ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ Wave (h i) (h j) (h k) (h l)

theorem Wave.turn {a b c d : ℝ} (w : Wave a b c d) : Wave b c d a := by
  unfold Wave at *
  tauto
theorem Wave.flip {a b c d : ℝ} (w : Wave a b c d) : Wave d c b a := by
  unfold Wave at *
  tauto

private def Around (a b c d : Fin 6) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
  (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c)

private theorem shift {i j k l : Fin 6} (a : i < j) (b : j < k) (c : k < l)
    (m : Fin 6) : Around (i+m) (j+m) (k+m) (l+m) := by
  unfold Around
  simp only [Fin.lt_def,Fin.val_add] at *
  omega

private theorem reflect {i j k l : Fin 6} (a : i < j) (b : j < k) (c : k < l)
    (m : Fin 6) : Around (-l+m) (-k+m) (-j+m) (-i+m) := by
  unfold Around
  simp only [Fin.lt_def,Fin.val_add,Fin.val_neg] at *
  split_ifs <;> omega

private theorem around_good {h : Fin 6 → ℝ} {i j k l : Fin 6} (s : Around i j k l)
    (w : Wave (h i) (h j) (h k) (h l)) : Good h := by
  rcases s with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨_,_,_,_,a,b,c,w⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn.turn⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn.turn.turn⟩

theorem unlabel {h : Fin 6 → ℝ} {f : Fin 6 → Fin 6}
    (ord : Order6 f) (g : Good (h ∘ f)) : Good h := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  simp only [Function.comp_apply] at w
  rcases ord with e|e
  · rw [e i,e j,e k,e l] at w
    exact around_good (shift a b c _) w
  · rw [e i,e j,e k,e l] at w
    exact around_good (reflect a b c _) w.flip

theorem transfer {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (g : Good (fun i => H (K.curve (t i))-s)) : FourCuts K H s := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  exact ⟨_,_,_,_,ord a,ord b,ord c,
    (ord.monotone (show l ≤ 5 by omega)).trans_lt
      (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) 1)),w⟩
end Tame.Hull
-- END ORIGINAL: Cuts
end
end

/-! ## Order Extension -/

section
-- BEGIN ORIGINAL: OrderExtension


@[expose] public section

/-!
# Extending a prescribed order along all vertical lines at once

First extend nondecreasing data using a compact minimum with a penalty
for moving across lines or upwards. For strictly ordered data, apply the
construction in both directions. The two resulting ambient motions meet
at the sum of the old and new heights.
-/
namespace Tame.PairArc
open Set
noncomputable section
variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

private def cost (p q : E) : ℝ := dist p.2 q.2 + max (p.1 - q.1) 0

private theorem cost_cont : Continuous (Function.uncurry cost) := by
  unfold Function.uncurry cost
  fun_prop

private theorem cost_zero {p q : E} (e : cost p q = 0) : p.2 = q.2 ∧ p.1 ≤ q.1 := by
  unfold cost at e
  have h : 0 ≤ max (p.1 - q.1) 0 := le_max_right _ _
  have d : 0 ≤ dist p.2 q.2 := dist_nonneg
  exact ⟨dist_eq_zero.mp (by linarith),by linarith [le_max_left (p.1-q.1) 0]⟩

theorem mono_extension (u : A → E) (v : A → ℝ) (cu : Continuous u) (cv : Continuous v)
    (ord : ∀ a b, (u a).2 = (u b).2 → (u a).1 ≤ (u b).1 → v a ≤ v b) :
    ∃ B : E → ℝ, Continuous B ∧ (∀ z : ℂ, Monotone (fun x : ℝ => B (x,z))) ∧
      ∀ a, B (u a) = v a := by
  let f (q : A × A) := cost (u q.1) (u q.2)
  let g (q : A × A) := v q.1 - v q.2
  have cf : Continuous f := cost_cont.comp ((cu.comp continuous_fst).prodMk (cu.comp continuous_snd))
  have cg : Continuous g := (cv.comp continuous_fst).sub (cv.comp continuous_snd)
  have nn : ∀ a, 0 ≤ f a := fun _ => add_nonneg dist_nonneg (le_max_right _ _)
  have eq : ∀ a, f a = 0 → g a ≤ 0 := by
    intro a h
    obtain ⟨e,l⟩ := cost_zero (p := u a.1) (q := u a.2) h
    exact sub_nonpos.mpr (ord _ _ e l)
  obtain ⟨w,cw,mw,zw,bound⟩ := continuous_majorant cf cg nn eq
  let V (p : E) (a : A) := v a + w (cost p (u a))
  have cV : Continuous (Function.uncurry V) :=
    (cv.comp continuous_snd).add (cw.comp (cost_cont.comp
      (continuous_fst.prodMk (cu.comp continuous_snd))))
  have low (p) : BddBelow (V p '' univ) :=
    (isCompact_univ.image (cV.comp (continuous_const.prodMk continuous_id))).bddBelow
  refine ⟨fun p => sInf (V p '' univ),isCompact_univ.continuous_sInf (f := V) cV,?_,?_⟩
  · intro z x y le
    refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨a,_,rfl⟩
    refine le_trans (csInf_le (low (x,z)) (mem_image_of_mem _ (mem_univ a))) ?_
    exact add_le_add le_rfl (mw (add_le_add le_rfl
      (max_le_max (sub_le_sub le le_rfl) le_rfl)))
  · intro a
    apply le_antisymm
    · refine le_trans (csInf_le (low (u a)) (mem_image_of_mem _ (mem_univ a))) ?_
      simp [V,cost,zw]
    refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨b,_,rfl⟩
    exact (sub_le_iff_le_add'.mp (bound (a,b)))

theorem ordered_motion {S : Set E} (c : IsCompact S) (ne : S.Nonempty)
    (h : E → ℝ) (ch : Continuous h)
    (ord : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → x.1 < y.1 → h x < h y) :
    Motion S ((fun x : E => (h x,x.2)) '' S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp c
  letI : Nonempty S := ne.to_subtype
  let u (a : S) := a.val
  let v (a : S) := (h a.val,a.val.2)
  have cu : Continuous u := continuous_subtype_val
  have cv : Continuous v := (ch.comp cu).prodMk cu.snd
  have fw : ∀ a b, (u a).2 = (u b).2 → (u a).1 ≤ (u b).1 → (v a).1 ≤ (v b).1 := by
    intro a b e l
    rcases l.eq_or_lt with le|lt
    · exact le_of_eq (congrArg h (Prod.ext le e))
    exact (ord _ a.property _ b.property e lt).le
  have bw : ∀ a b, (v a).2 = (v b).2 → (v a).1 ≤ (v b).1 → (u a).1 ≤ (u b).1 := by
    intro a b e l
    exact le_of_not_gt fun lt => l.not_gt (ord _ b.property _ a.property e.symm lt)
  obtain ⟨F,cF,mF,eF⟩ := mono_extension u _ cu cv.fst fw
  obtain ⟨G,cG,mG,eG⟩ := mono_extension v _ cv cu.fst bw
  apply (add_mono_motion F cF mF S).trans
  apply Motion.symm
  have back := add_mono_motion G cG mG ((fun x : E => (h x,x.2)) '' S)
  rw [image_image] at back
  convert back using 1
  apply image_congr
  intro x hx
  have l : F x = h x := eF ⟨x,hx⟩
  have r : G (h x,x.2) = x.1 := eG ⟨x,hx⟩
  simp only [l,r,add_comm]

end
end Tame.PairArc
-- END ORIGINAL: OrderExtension
end
end

/-! ## Torus Obstruction -/

section
-- BEGIN ORIGINAL: TorusObstruction


@[expose] public section
open Set Real MO202487
namespace Tame.Direct
noncomputable section
def radxy (p : R3) := √(p 0 ^ 2 + p 1 ^ 2)
def clip (r : ℝ) := max 1 (min 3 r)
def restore (r : ℝ) := (13 - 3 / max (1/3) (min 3 r))/4
def k (t : ℝ) := 3/(t*(13-4*t))
def j (t : ℝ) := 4/(13-4*t)
def scale (a b : ℝ) (p : R3) : R3 := ![a*p 0,a*p 1,b*p 2]
lemma rs (a b : ℝ) (p : R3) (ha : 0 < a) : radxy (scale a b p) = a*radxy p := by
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

lemma cscale {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => scale (f p) (g p) p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [scale] <;> fun_prop
lemma ckj {f : R3 → ℝ} (hf : Continuous f) (b : ∀ p, f p ∈ Icc (1:ℝ) 3) :
    Continuous (fun p => k (f p)) ∧ Continuous (fun p => j (f p)) := by
  have d : ∀ p, 13-4*f p ≠ 0 := fun p => by linarith [(b p).2]
  exact ⟨continuous_const.div (hf.mul (continuous_const.sub (continuous_const.mul hf)))
    (fun p => mul_ne_zero (by linarith [(b p).1]) (d p)),
    continuous_const.div (continuous_const.sub (continuous_const.mul hf)) d⟩

def radial : R3 ≃ₜ R3 where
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
      have nz (p : R3) : max (1/3 : ℝ) (min 3 (√(p 0^2+p 1^2))) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      fun_prop (disch := exact nz)
    obtain ⟨a,b⟩ := ckj c (fun _ => rb _)
    exact cscale (a.inv₀ fun p => (kp (rb _)).1.ne') (b.inv₀ fun p => (kp (rb _)).2.ne')

def coord : Space ≃ₜ R3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph
theorem coordcircle : coord '' roundCircle = hopf₁ := by
  ext x
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨Real.cos_sq_add_sin_sq t,rfl⟩
  rintro ⟨h,e⟩
  let z : Circle := ⟨⟨x 0,x 1⟩,by
    change (⟨x 0,x 1⟩ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_def,Complex.normSq_apply]
    simp only
    rw [← sq,← sq,h,Real.sqrt_one]⟩
  have eq : phase (Complex.arg z) = (z : ℂ) := congrArg (fun a : Circle => (a:ℂ)) (Circle.exp_arg z)
  refine ⟨_,⟨Complex.arg z,rfl⟩,?_⟩
  funext i; fin_cases i
  · exact (phase_re _).symm.trans (congrArg Complex.re eq)
  · exact (phase_im _).symm.trans (congrArg Complex.im eq)
  · exact e.symm

lemma match_torus : (coord.trans radial) '' torusTrefoil false = range A := by
  rw [torusTrefoil,← range_comp]
  apply congrArg range
  funext t
  let r := 2+cos (3*t)
  have l : 1 ≤ r := by unfold r; linarith [neg_one_le_cos (3*t)]
  have h : r ≤ 3 := by unfold r; linarith [cos_le_one (3*t)]
  have p : 0 < r := by linarith
  let X : R3 := ![r*cos (2*t),r*sin (2*t),sin (3*t)]
  have er : radxy X = r := by
    change √((r*cos (2*t))^2+(r*sin (2*t))^2) = r
    rw [show (r*cos (2*t))^2+(r*sin (2*t))^2 = r^2 by
      linear_combination r^2 * Real.cos_sq_add_sin_sq (2*t),Real.sqrt_sq p.le]
  change scale (k (clip (radxy X))) (j (clip (radxy X))) X = A t
  rw [er,show clip r = r by simp [clip,min_eq_right h,max_eq_right l]]
  have d : 13-4*r = den t := by unfold r den; ring
  have hd := den_pos t
  funext i
  fin_cases i <;> simp [scale,k,j,d,X,A,rad,height] <;> field_simp

theorem obstruction (m : Bool) : ¬ ∃ H : Space ≃ₜ Space, H '' torusTrefoil m = roundCircle := by
  rintro ⟨H,h⟩
  let F := AffineHexagon.mirrorHomeomorph m
  have e : F '' torusTrefoil false = torusTrefoil m := by
    change AffineHexagon.mirrorPoint m '' torusTrefoil false = torusTrefoil m
    simpa using AffineHexagon.mirror_torus m false
  apply not_homeomorphic_knot
  refine ⟨(coord.trans radial).symm.trans (F.trans (H.trans coord)),?_⟩
  rw [← match_torus]
  change (coord ∘ H ∘ F ∘ (coord.trans radial).symm) '' _ = _
  rw [image_comp,image_comp,image_comp,Homeomorph.image_symm,preimage_image_eq _ (coord.trans radial).injective,e,h,coordcircle]
end
end Tame.Direct
-- END ORIGINAL: TorusObstruction
end
end

/-! ## Signs -/

section
-- BEGIN ORIGINAL: Signs


@[expose] public section
namespace Tame.Hull
/-! The two heights p and q are positive multiples of the heights of the
intersections on WZ and UV. The two additional weighted sums lie on AU and ZD. -/
private theorem pick {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : 0 < a*x+b*y) : 0 < x ∨ 0 < y := by
  by_contra! h
  exact p.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h.1)
    (mul_nonpos_of_nonneg_of_nonpos hb.le h.2))

private theorem pickWeak {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : 0 ≤ a*x+b*y) : 0 ≤ x ∨ 0 ≤ y := by
  by_contra! h
  exact p.not_gt (add_neg (mul_neg_of_pos_of_neg ha h.1) (mul_neg_of_pos_of_neg hb h.2))

private theorem blocks {h : Fin 6 → ℝ}
    (a : 0 < h 0 ∨ 0 < h 1) (b : h 1 ≤ 0 ∨ h 2 ≤ 0)
    (c : 0 ≤ h 3 ∨ 0 ≤ h 4) (d : h 4 < 0 ∨ h 5 < 0)
    (strong : (h 1 < 0 ∨ h 2 < 0) ∨ (0 < h 3 ∨ 0 < h 4)) : Good h := by
  rcases strong with b'|c'
  · rcases a with a|a <;> rcases b' with b'|b' <;> rcases c with c|c <;> rcases d with d|d
    all_goals
      first | exact False.elim (lt_asymm a b') | exact False.elim (d.not_ge c) |
        refine ⟨_,_,_,_,?_,?_,?_,Or.inr (Or.inl ⟨a.le,b',c,d⟩)⟩ <;> decide
  · rcases a with a|a <;> rcases b with b|b <;> rcases c' with c'|c' <;> rcases d with d|d
    all_goals
      first | exact False.elim (a.not_ge b) | exact False.elim (lt_asymm c' d) |
        refine ⟨_,_,_,_,?_,?_,?_,Or.inl ⟨a,b,c',d.le⟩⟩ <;> decide

private theorem negGood {h : Fin 6 → ℝ} (g : Good (fun i => -h i)) : Good h := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  refine ⟨i,j,k,l,a,b,c,?_⟩
  simp only [Wave,neg_pos,neg_nonneg,neg_neg_iff_pos,neg_nonpos] at w
  unfold Wave
  tauto

private theorem combine {h : Fin 6 → ℝ} {a b c u w z r s m n t p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u)
    (hw : 0 < w) (hz : 0 < z) (hr : 0 < r) (hs : 0 < s)
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (e : a*h 0+c*h 1 = m*p-n*q)
    (f : u*h 1+b*h 2 = q) (g : w*h 3+z*h 4 = p)
    (k : r*h 4+w*h 5 = s*q-t*p)
    (hp : 0 ≤ p) (hq : q ≤ 0) (diff : 0 < p ∨ q < 0) : Good h := by
  have pos : 0 < m*p-n*q ∧ s*q-t*p < 0 := by
    rcases diff with pos|neg
    · exact ⟨sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hn.le hq).trans_lt (mul_pos hm pos)),
        sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hs.le hq).trans_lt (mul_pos ht pos))⟩
    exact ⟨sub_pos.mpr ((mul_neg_of_pos_of_neg hn neg).trans_le (mul_nonneg hm.le hp)),
      sub_neg.mpr ((mul_neg_of_pos_of_neg hs neg).trans_le (mul_nonneg ht.le hp))⟩
  apply blocks (pick ha hc (e.symm ▸ pos.1 : 0 < a*h 0+c*h 1))
  · by_contra! bad
    linarith [mul_pos hu bad.1,mul_pos hb bad.2]
  · exact pickWeak hw hz (g.symm ▸ hp)
  · by_contra! bad
    linarith [mul_nonneg hr.le bad.1,mul_nonneg hw.le bad.2]
  · rcases diff with pos|neg
    · exact Or.inr (pick hw hz (g.symm ▸ pos))
    left
    by_contra! bad
    linarith [mul_nonneg hu.le bad.1,mul_nonneg hb.le bad.2]

private theorem three {a b c d x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (e : a*x+b*y = 0) (f : c*y+d*z = 0) :
    (0 < x ∧ y < 0 ∧ 0 < z) ∨ (x < 0 ∧ 0 < y ∧ z < 0) ∨ (x = 0 ∧ y = 0 ∧ z = 0) := by
  rcases lt_trichotomy y 0 with neg|eq|pos
  · exact Or.inl ⟨pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hb neg] : 0 < a*x)
      ha.le,neg,pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hc neg] : 0 < d*z) hd.le⟩
  · subst y
    simp [ha.ne',hd.ne'] at e f
    exact Or.inr (Or.inr ⟨e,rfl,f⟩)
  refine Or.inr (Or.inl ⟨?_,pos,?_⟩)
  · by_contra! h
    linarith [mul_nonneg ha.le h,mul_pos hb pos]
  · by_contra! h
    linarith [mul_nonneg hd.le h,mul_pos hc pos]

theorem signs {h : Fin 6 → ℝ} {a b c u w z r s m n t p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u)
    (hw : 0 < w) (hz : 0 < z) (hr : 0 < r) (hs : 0 < s)
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (e : a*h 0+c*h 1 = m*p-n*q)
    (f : u*h 1+b*h 2 = q) (g : w*h 3+z*h 4 = p)
    (k : r*h 4+w*h 5 = s*q-t*p)
    (nonzero : (∀ i, h i = 0) → False) (opp : p*q ≤ 0) : Good h := by
  by_cases diff : p ≠ 0 ∨ q ≠ 0
  · have split : (0 ≤ p ∧ q ≤ 0 ∧ (0 < p ∨ q < 0)) ∨
        (p ≤ 0 ∧ 0 ≤ q ∧ (p < 0 ∨ 0 < q)) := by
      rcases mul_nonpos_iff.mp opp with h|h <;> grind
    rcases split with ⟨hp,hq,o⟩|⟨hp,hq,o⟩
    · exact combine ha hb hc hu hw hz hr hs hm hn ht e f g k hp hq o
    apply negGood
    apply combine (p := -p) (q := -q) ha hb hc hu hw hz hr hs hm hn ht
    · linarith
    · linarith
    · linarith
    · linarith
    · exact neg_nonneg.mpr hp
    · exact neg_nonpos.mpr hq
    · simpa using o
  push Not at diff
  rw [diff.1,diff.2,mul_zero,mul_zero,sub_zero] at e k
  rw [diff.2] at f
  rw [diff.1] at g
  rcases three ha hc hu hb e f with ⟨A,U,V⟩|⟨A,U,V⟩|⟨A,U,V⟩ <;>
    rcases three hw hz hr hw g k with ⟨W,Z,D⟩|⟨W,Z,D⟩|⟨W,Z,D⟩
  · exact ⟨0,1,2,4,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,Z.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,W.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,W.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,W.le⟩))⟩
  · exact ⟨0,1,2,4,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,Z.le⟩))⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,W.ge⟩))⟩
  · exact ⟨0,3,4,5,by decide,by decide,by decide,Or.inr (Or.inr (Or.inr ⟨A.le,W,Z.le,D⟩))⟩
  · exact ⟨0,3,4,5,by decide,by decide,by decide,Or.inr (Or.inl ⟨A.ge,W,Z.le,D⟩)⟩
  · apply False.elim
    apply nonzero
    intro i
    fin_cases i <;> assumption
end Tame.Hull
-- END ORIGINAL: Signs
end
end

/-! ## Ear -/

section
-- BEGIN ORIGINAL: Ear


@[expose] public section
namespace Tame.Direct
open Set PairArc Triangle
noncomputable section
def L (A B : Space) := edge A B '' Icc (0:ℝ) 1
def T (A B C : Space) : Set Space :=
  {p | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ p = a • A + b • B + c • C}
def Easy (S : Set Space) := ∃ F : Space ≃ₜ Space, F '' S = roundCircle
def Basis4 (A B C D : Space) := Submodule.span ℝ {B-A,C-A,D-A} = ⊤

lemma compactL (A B : Space) : IsCompact (L A B) :=
  isCompact_Icc.image (by unfold edge; fun_prop)

lemma LE (F : Space ≃ᵃ[ℝ] Space) (A B : Space) :
    F '' L A B = L (F A) (F B) := by
  rw [L,L,image_image]
  apply image_congr
  intro t _
  rw [affine_formula F (edge A B t),affine_formula F A,affine_formula F B]
  simp only [edge,map_add,map_smul]
  module

lemma slide {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (u v : X → E) (cu : Continuous u) (cv : Continuous v)
    (eq : ∀ a, (u a).2 = (v a).2)
    (ord : ∀ a b, (u a).2 = (u b).2 → ((u a).1 ≤ (u b).1 ↔ (v a).1 ≤ (v b).1)) :
    ∃ F : E ≃ₜ E, F '' range u = range v := by
  obtain ⟨F,cF,mF,eF⟩ := mono_extension u _ cu cv.fst (fun a b e => (ord a b e).mp)
  obtain ⟨G,cG,mG,eG⟩ := mono_extension v _ cv cu.fst (fun a b e =>
    (ord a b (by rw [eq,eq,e])).mpr)
  have a := add_mono_motion F cF mF (range u)
  have b := add_mono_motion G cG mG (range v)
  rw [← range_comp] at a b
  have h : (fun p : E => (p.1+F p,p.2)) ∘ u = (fun p : E => (p.1+G p,p.2)) ∘ v := by
    funext i
    simp only [Function.comp_apply,eF,eG,eq,add_comm]
  rw [h] at a
  obtain ⟨H,_,_,_,out⟩ := a.trans b.symm
  exact ⟨H 1,out⟩

def roof (t : ℝ) := min (2*t) (2-2*t)
def ridge (t : Time) : E := (roof t,t.val)
def base (t : Time) : E := (0,t.val)

lemma dropRoof (S : Set E) (c : IsCompact S)
    (free : ∀ t : Time, ∀ h : ℝ, 0 ≤ h → h ≤ roof t → (h,(t.val:ℂ)) ∈ S → roof t = 0) :
    ∃ F : E ≃ₜ E, F '' (range ridge ∪ S) = range base ∪ S := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp c
  let u : Time ⊕ S → E := Sum.elim ridge Subtype.val
  let v : Time ⊕ S → E := Sum.elim base Subtype.val
  have cu : Continuous u := continuous_sum_dom.mpr ⟨by change Continuous ridge; unfold ridge roof; fun_prop,continuous_subtype_val⟩
  have cv : Continuous v := continuous_sum_dom.mpr ⟨by change Continuous base; unfold base; fun_prop,continuous_subtype_val⟩
  have eq (x) : (u x).2 = (v x).2 := by cases x <;> rfl
  have bounds (t : Time) (x : S) (e : (t.val:ℂ) = x.val.2) :
      roof t = 0 ∨ x.val.1 < 0 ∨ roof t < x.val.1 := by
    by_cases neg : x.val.1 < 0
    · exact Or.inr (Or.inl neg)
    by_cases hi : roof t < x.val.1
    · exact Or.inr (Or.inr hi)
    exact Or.inl (free t _ (le_of_not_gt neg) (le_of_not_gt hi) (by rw [e]; exact x.property))
  have nn (t : Time) : 0 ≤ roof t := le_min (by linarith [t.property.1]) (by linarith [t.property.2])
  have ord (x y) (e : (u x).2 = (u y).2) : (u x).1 ≤ (u y).1 ↔ (v x).1 ≤ (v y).1 := by
    rcases x with t|x <;> rcases y with r|y
    · have tr : t = r := Subtype.ext (Complex.ofReal_injective e)
      subst r; simp
    · change roof t ≤ y.val.1 ↔ 0 ≤ y.val.1
      rcases bounds t y e with h|h|h <;> constructor <;> intro <;> linarith [nn t]
    · change x.val.1 ≤ roof r ↔ x.val.1 ≤ 0
      rcases bounds r x e.symm with h|h|h <;> constructor <;> intro <;> linarith [nn r]
    · rfl
  simpa only [u,v,Set.Sum.elim_range,Subtype.range_coe] using slide u v cu cv eq ord

def X : Space := !₂[0,0,0]
def Y : Space := !₂[1,1/2,0]
def Z : Space := !₂[0,1,0]
def chart (A B C D : Space) : Space →ᵃ[ℝ] Space :=
  AffineMap.const ℝ Space A +
   ((EuclideanSpace.projₗ 0).smulRight ((B-A) - (1/2 : ℝ) • (C-A)) +
    (EuclideanSpace.projₗ 1).smulRight (C-A) +
    (EuclideanSpace.projₗ 2).smulRight (D-A) : Space →ₗ[ℝ] Space).toAffineMap
lemma chart_apply (A B C D p : Space) : chart A B C D p =
    A + (p 0 • ((B-A) - (1/2 : ℝ) • (C-A)) + p 1 • (C-A) + p 2 • (D-A)) := rfl
lemma chartEquiv {A B C D : Space} (b : Basis4 A B C D) :
    ∃ F : Space ≃ᵃ[ℝ] Space, F X = A ∧ F Y = B ∧ F Z = C ∧ F !₂[0,0,1] = D := by
  let F := chart A B C D
  have sur : Function.Surjective F.linear := by
    intro x
    have mem : x ∈ Submodule.span ℝ {B-A,C-A,D-A} := b.symm ▸ Submodule.mem_top
    obtain ⟨p,y,hy,e⟩ := Submodule.mem_span_insert.mp mem
    obtain ⟨q,r,eq⟩ := Submodule.mem_span_pair.mp hy
    refine ⟨!₂[p,q+p/2,r],?_⟩
    change 0 + (p • ((B-A) - (1/2:ℝ) • (C-A)) + (q+p/2) • (C-A) + r • (D-A)) = x
    rw [e,← eq]; module
  have bij := (AffineMap.linear_bijective_iff F).mp (show Function.Bijective F.linear from
    ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩)
  refine ⟨AffineEquiv.ofBijective bij,?_⟩
  change F X = A ∧ F Y = B ∧ F Z = C ∧ F !₂[0,0,1] = D
  simp [F,chart_apply,X,Y,Z,Matrix.cons_val]
end
end Tame.Direct
-- END ORIGINAL: Ear
end
end

/-! ## Move -/

section
-- BEGIN ORIGINAL: Move


@[expose] public section
namespace Tame.Direct
open Set PairArc
noncomputable section
def hom (F : Space ≃ᵃ[ℝ] Space) : Space ≃ₜ Space :=
  ⟨F.toEquiv,F.continuous_of_finiteDimensional,F.symm.continuous_of_finiteDimensional⟩

lemma roof_image : coordinates.symm '' range ridge = L X Y ∪ L Y Z := by
  ext p
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    rcases le_total (2*t.val) (2-2*t.val) with e|e
    · left
      refine ⟨2*t.val,⟨by linarith [t.property.1],by linarith⟩,?_⟩
      ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_left e,X,Y,edge,Matrix.cons_val] <;> ring
    right
    refine ⟨2*t.val-1,⟨by linarith,by linarith [t.property.2]⟩,?_⟩
    ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_right e,Y,Z,edge,Matrix.cons_val] <;> ring
  rintro (⟨s,⟨l,h⟩,rfl⟩|⟨s,⟨l,h⟩,rfl⟩)
  · refine ⟨_,⟨⟨s/2,by constructor <;> linarith⟩,rfl⟩,?_⟩
    have e : 2*(s/2) ≤ 2-2*(s/2) := by linarith
    ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_left e,X,Y,edge,Matrix.cons_val] <;> ring
  refine ⟨_,⟨⟨(1+s)/2,by constructor <;> linarith⟩,rfl⟩,?_⟩
  have e : 2-2*((1+s)/2) ≤ 2*((1+s)/2) := by linarith
  ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_right e,Y,Z,edge,Matrix.cons_val] <;> ring

lemma base_image : coordinates.symm '' range base = L X Z := by
  ext p
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨_,t.property,?_⟩
    ext i; fin_cases i <;> simp [coordinates,base,X,Z,edge,Matrix.cons_val]
  rintro ⟨s,h,rfl⟩
  refine ⟨_,⟨⟨s,h⟩,rfl⟩,?_⟩
  ext i; fin_cases i <;> simp [coordinates,base,X,Z,edge,Matrix.cons_val]

lemma ear {A B C D : Space} (b : Basis4 A B C D) (S : Set Space) (c : IsCompact S)
    (free : ∀ p ∈ S, p ∈ T A B C → p=A ∨ p=C)
    (done : Easy (L A C ∪ S)) : Easy ((L A B ∪ L B C) ∪ S) := by
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv b
  let H := coordinates.symm.trans (hom F)
  have one : H '' range ridge = L (F X) (F Y) ∪ L (F Y) (F Z) := by
    change (F ∘ coordinates.symm) '' _ = _
    rw [image_comp,roof_image,image_union,LE,LE]
  have two : H '' range base = L (F X) (F Z) := by
    change (F ∘ coordinates.symm) '' _ = _
    rw [image_comp,base_image,LE]
  have fr (t : Time) (h : ℝ) (lo : 0 ≤ h) (hi : h ≤ roof t)
      (mem : (h,(t.val:ℂ)) ∈ H.symm '' S) : roof t = 0 := by
    obtain ⟨p,hp,ep⟩ := mem
    have eq := (H.symm_apply_eq.mp ep)
    have a := (le_min_iff.mp hi).1
    have d := (le_min_iff.mp hi).2
    have ht : p ∈ T (F X) (F Y) (F Z) := by
      refine ⟨1-t.val-h/2,h,t.val-h/2,by linarith,lo,by linarith,by ring,?_⟩
      rw [eq]
      change F !₂[h,t.val,0] = _
      have e : (!₂[h,t.val,0] : Space) = (1-t.val-h/2) • X + h • Y + (t.val-h/2) • Z := by
        ext i; fin_cases i <;> simp [X,Y,Z,Matrix.cons_val] <;> ring
      rw [e,affine_formula F,affine_formula F X,affine_formula F Y,affine_formula F Z]
      simp only [map_add,map_smul]; module
    rw [eq] at hp ht
    rcases free _ hp ht with e|e
    · have z : t.val = 0 := congrArg (fun q : Space => q 1) (F.injective e)
      norm_num [roof,z]
    have z : t.val = 1 := congrArg (fun q : Space => q 1) (F.injective e)
    norm_num [roof,z]
  obtain ⟨G,g⟩ := dropRoof _ (c.image H.symm.continuous) fr
  obtain ⟨K,k⟩ := done
  refine ⟨H.symm.trans (G.trans (H.trans K)),?_⟩
  change (K ∘ H ∘ G ∘ H.symm) '' _ = _
  rw [← one,image_comp,image_comp,image_comp,image_union,show H.symm '' (H '' range ridge) = range ridge from H.toEquiv.symm_image_image _,g,image_union,two,show H '' (H.symm '' S) = S from H.toEquiv.image_symm_image _,k]
private def triangle : Fin 3 → Space := ![!₂[0,0,0], !₂[0,1,0], !₂[0,0,1]]

private theorem triangle_embedding : Function.Injective (polygonMap triangle) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  have a := congrArg (fun v : Space => v 1) e
  have b := congrArg (fun v : Space => v 2) e
  have h := s.property
  have g := t.property
  simp only [mem_Ico] at h g
  fin_cases i <;> fin_cases j
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 1 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 1 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]

private theorem triangle_unknot : IsUnknot (range (polygonMap triangle)) := by
  obtain ⟨K,e,_⟩ := polygon_knot (n := 0) triangle triangle_embedding
  have zero : ∀ t, K.curve t 0 = 0 := by
    intro t
    obtain ⟨⟨i,s⟩,h⟩ := (show K.curve t ∈ range (polygonMap triangle) by rw [← e]; exact mem_range_self t)
    rw [← h]
    have flat : ∀ j, triangle j 0 = 0 := by intro j; fin_cases j <;> rfl
    simp [polygonMap,edge,flat]
  rw [← e]
  apply PairArc.projected_loop _ K.continuous K.periodic
  intro x hx y hy eq
  apply K.embedded hx hy
  ext i
  fin_cases i
  · exact (zero x).trans (zero y).symm
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq

lemma tri {A B C D : Space} (b : Basis4 A B C D) : Easy (L A B ∪ L B C ∪ L C A) := by
  have b' : Basis4 (triangle 0) (triangle 1) (triangle 2) !₂[1,0,0] := by
    apply Triangle.span_of_det₃_ne
    change ((0:ℝ)-0)*((0-0)*(0-0)-(1-0)*(0-0))-(1-0)*((0-0)*(0-0)-(1-0)*(1-0))+(0-0)*((0-0)*(0-0)-(0-0)*(1-0)) ≠ 0
    norm_num
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv b
  obtain ⟨G,g,h,j,_⟩ := chartEquiv b'
  obtain ⟨K,_,_,_,k⟩ := triangle_unknot
  have eq : range (polygonMap triangle) = L (triangle 0) (triangle 1) ∪ L (triangle 1) (triangle 2) ∪ L (triangle 2) (triangle 0) := by
    rw [polygon_trace]
    ext x
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,e⟩
      fin_cases i
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr e)
      exact Or.inr e
    rintro ((e|e)|e)
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    exact ⟨2,e⟩
  refine ⟨(hom F.symm).trans ((hom G).trans (K 1)),?_⟩
  change (K 1 ∘ G ∘ F.symm) '' _ = _
  rw [image_comp,image_comp,← k,eq]
  simp only [image_union,LE,AffineEquiv.symm_apply_apply,g,h,j]
  rfl
end
end Tame.Direct
-- END ORIGINAL: Move
end
end

/-! ## Heights -/

section
-- BEGIN ORIGINAL: Heights


@[expose] public section
namespace Tame.Direct
open Set Triangle Filter Topology
noncomputable section
abbrev Form := Space →ₗ[ℝ] ℝ
lemma heights {A B C D : Space} (sp : Basis4 A B C D) (a b c d : ℝ) :
    ∃ (H : Form) (s : ℝ), H A-s=a ∧ H B-s=b ∧ H C-s=c ∧ H D-s=d := by
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv sp
  let G : Form := (b-(a+c)/2) • EuclideanSpace.projₗ 0 + (c-a) • EuclideanSpace.projₗ 1 +
    (d-a) • EuclideanSpace.projₗ 2
  have e (x : Space) : (G.comp F.symm.linear.toLinearMap) (F x) - (-G (F.symm 0)-a) = G x + a := by
    have q := affine_formula F.symm (F x)
    rw [F.symm_apply_apply] at q
    have w := congrArg G q
    rw [map_add] at w
    change G (F.symm.linear (F x)) - _ = _
    linarith
  refine ⟨G.comp F.symm.linear.toLinearMap,-G (F.symm 0)-a,?_⟩
  iterate 4 rw [e]
  change (b-(a+c)/2)*0+(c-a)*0+(d-a)*0+a=a ∧
    (b-(a+c)/2)*1+(c-a)*(1/2)+(d-a)*0+a=b ∧
    (b-(a+c)/2)*0+(c-a)*1+(d-a)*0+a=c ∧
    (b-(a+c)/2)*0+(c-a)*0+(d-a)*1+a=d
  constructor <;> [ring;constructor <;> [ring;constructor <;> ring]]

lemma Lrev (A B : Space) : L A B = L B A := by
  have sub (P Q : Space) : L P Q ⊆ L Q P := by
    rintro _ ⟨s,⟨l,h⟩,rfl⟩
    exact ⟨1-s,⟨by linarith,by linarith⟩,by simp [edge,add_comm]⟩
  exact Subset.antisymm (sub _ _) (sub _ _)

lemma edgeH (H : Form) (s : ℝ) (A B : Space) (t : ℝ) :
    H (edge A B t)-s = (1-t)*(H A-s)+t*(H B-s) := by
  simp only [edge,map_add,map_smul,smul_eq_mul]; ring
lemma triH (H : Form) (s : ℝ) (A B C : Space) {a b c : ℝ} (e : a+b+c=1) :
    H (a • A + b • B + c • C)-s = a*(H A-s)+b*(H B-s)+c*(H C-s) := by
  simp only [map_add,map_smul,smul_eq_mul]; linear_combination s*e

lemma flat {A B C p : Space} {H : Form} {s : ℝ}
    (a : H A-s=0) (b : H B-s=0) (c : H C-s=0) (t : p ∈ T A B C) : H p-s=0 := by
  obtain ⟨_,_,_,_,_,_,n,rfl⟩ := t
  rw [triH H s _ _ _ n,a,b,c]; ring

lemma incident {A B C D p : Space} (sp : Basis4 A B C D) (t : p ∈ T A B C)
    (e : p ∈ L C D ∨ p ∈ L D A) : p=A ∨ p=C := by
  obtain ⟨H,s,a,b,c,d⟩ := heights sp 0 0 0 1
  have f := flat a b c t
  rcases e with ⟨r,_,rfl⟩|⟨r,_,rfl⟩
  · rw [edgeH,c,d] at f
    right; rw [show r = 0 by linarith,edge_zero]
  rw [edgeH,a,d] at f
  left; rw [show r = 1 by linarith,edge_one]

def Hit (A B C D E : Space) := ∃ p ∈ L D E, p ∈ T A B C
abbrev V6 := Fin 6 → Space
def GP (v : V6) := ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) →
    Basis4 (v i) (v j) (v k) (v l)
open WeakSakuma WeakSakuma.Position in
lemma denseGP {v : V6} {P : V6 → Prop} (h : ∀ᶠ w in 𝓝 v, P w) : ∃ w, P w ∧ GP w := by
  let f : (Fin 6 → R3) → V6 := fun p i => !₂[(p i).1,(p i).2.1,(p i).2.2]
  have cf : Continuous f := by
    apply continuous_pi; intro i
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro j
    fin_cases j
    · exact (continuous_apply i).fst
    · exact (continuous_apply i).snd.fst
    exact (continuous_apply i).snd.snd
  let p : Fin 6 → R3 := fun i => (v i 0,v i 1,v i 2)
  have fp : f p = v := by funext i; ext j; fin_cases j <;> rfl
  obtain ⟨S,sub,op,mem⟩ := mem_nhds_iff.mp h
  obtain ⟨q,m,_,g⟩ := simultaneous univ (op.preimage cf) (p:=p) (by exact show f p ∈ S by rwa [fp])
  refine ⟨f q,sub m,?_⟩
  rintro i j k l ⟨a,b,c,d,e,r⟩
  have t := g ⟨j,k,l,i,i,i,mem_univ _,mem_univ _,mem_univ _,d,e,r,⟨a,b,c⟩,⟨a,b,c⟩,⟨a,b,c⟩⟩
  apply span_of_det₃_ne
  change vol (q j-q i) (q k-q i) (q l-q i) ≠ 0 at t
  convert t using 2
  simp [det₃,vol,f,Matrix.cons_val_two]
  <;> ring
end
end Tame.Direct
-- END ORIGINAL: Heights
end
end

/-! ## Removal -/

section
-- BEGIN ORIGINAL: Removal


@[expose] public section
namespace Tame.Direct
open Set
lemma exclusive {A B C D E : Space} (b : Basis4 B C D A) (d : Basis4 A B C D)
    (e : Basis4 B C D E) (h : Hit A B C D E) : ¬ Hit B C D E A := by
  obtain ⟨H,s,hb,hc,hd,ha⟩ := heights b 0 0 0 1
  have he : H E-s ≠ 0 := by
    intro z
    have sub : Submodule.span ℝ {C-B,D-B,E-B} ≤ LinearMap.ker H := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl <;> simp only [SetLike.mem_coe,LinearMap.mem_ker,map_sub] <;> linarith
    rw [show Submodule.span ℝ {C-B,D-B,E-B} = ⊤ from e] at sub
    have y : H (A-B) = 0 := sub Submodule.mem_top
    rw [map_sub] at y; linarith
  obtain ⟨_,⟨t,⟨l,r⟩,rfl⟩,u⟩ := h
  have pos : 0 < t := by
    apply l.lt_of_ne
    intro m
    rw [← m,edge_zero] at u
    obtain ⟨G,q,x,y,z,w⟩ := heights d 0 0 0 1
    linarith [flat x y z u]
  obtain ⟨a,b',c,ap,_,_,n,eq⟩ := u
  have hh := edgeH H s D E t
  rw [eq,triH H s _ _ _ n,ha,hb,hc,hd] at hh
  have ep : 0 < H E-s := lt_of_le_of_ne (le_of_not_gt fun neg =>
    (show ¬ t*(H E-s)<0 by linarith) (mul_neg_of_pos_of_neg pos neg)) he.symm
  rintro ⟨_,⟨k,⟨kl,kr⟩,rfl⟩,m⟩
  have z := flat hb hc hd m
  rw [edgeH,ha] at z
  rcases kr.eq_or_lt with rfl|lt
  · linarith
  linarith [mul_pos (sub_pos.mpr lt) ep]

lemma quad {A B C D : Space} (b : Basis4 A B C D) (g : Basis4 A C D B) :
    Easy (L A B ∪ L B C ∪ (L C D ∪ L D A)) := by
  apply ear b _ ((compactL _ _).union (compactL _ _)) (fun _ e t => incident b t e)
  rw [← union_assoc]
  exact tri g

lemma pent {A B C D E : Space} (b : Basis4 A B C D) (e : Basis4 A B C E)
    (f : Basis4 A C D E) (g : Basis4 A D E C)
    (j : Basis4 B C D E) (k : Basis4 B C D A)
    (m : Basis4 B D E A) (n : Basis4 B E A D) :
    Easy (L A B ∪ L B C ∪ (L C D ∪ L D E ∪ L E A)) := by
  have step {P Q R S U : Space} (p : Basis4 P Q R S) (q : Basis4 P Q R U)
      (r : Basis4 P R S U) (u : Basis4 P S U R) (free : ¬ Hit P Q R S U) :
      Easy (L P Q ∪ L Q R ∪ (L R S ∪ L S U ∪ L U P)) := by
    apply ear p _ (((compactL _ _).union (compactL _ _)).union (compactL _ _))
    · rintro x ((h|h)|h) t
      · exact incident p t (.inl h)
      · exact (free ⟨x,h,t⟩).elim
      exact incident q t (.inr h)
    convert quad r u using 1
    ac_rfl
  by_cases hit : Hit A B C D E
  · convert step j k m n (exclusive k b j hit) using 1
    ac_rfl
  exact step b e f g hit

def Pierced (v : V6) := Hit (v 0) (v 1) (v 2) (v 3) (v 4) ∨ Hit (v 0) (v 1) (v 2) (v 4) (v 5)
lemma piercedGP {v : V6} (tr : TrefoilHexagon v) (g : GP v) : Pierced v := by
  by_contra fail
  obtain ⟨inj,m,K,_,_,_,k⟩ := tr
  apply obstruction m
  have h : Easy (range (polygonMap v)) := by
    have eq : range (polygonMap v) = L (v 0) (v 1) ∪ L (v 1) (v 2) ∪
        (L (v 2) (v 3) ∪ L (v 3) (v 4) ∪ L (v 4) (v 5) ∪ L (v 5) (v 0)) := by
      rw [polygon_trace]
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,t⟩
        fin_cases i
        · exact .inl (.inl t)
        · exact .inl (.inr t)
        · exact .inr (.inl (.inl (.inl t)))
        · exact .inr (.inl (.inl (.inr t)))
        · exact .inr (.inl (.inr t))
        exact .inr (.inr t)
      rintro ((t|t)|(((t|t)|t)|t))
      · exact ⟨0,t⟩
      · exact ⟨1,t⟩
      · exact ⟨2,t⟩
      · exact ⟨3,t⟩
      · exact ⟨4,t⟩
      exact ⟨5,t⟩
    rw [eq]
    apply ear (g 0 1 2 3 (by decide)) _ ((((compactL _ _).union (compactL _ _)).union
      (compactL _ _)).union (compactL _ _))
    · rintro x (((a|a)|a)|a) t
      · exact incident (g 0 1 2 3 (by decide)) t (.inl a)
      · exact (fail (.inl ⟨x,a,t⟩)).elim
      · exact (fail (.inr ⟨x,a,t⟩)).elim
      exact incident (g 0 1 2 5 (by decide)) t (.inr a)
    convert pent (g 0 2 3 4 (by decide)) (g 0 2 3 5 (by decide)) (g 0 3 4 5 (by decide))
      (g 0 4 5 3 (by decide)) (g 2 3 4 5 (by decide)) (g 2 3 4 0 (by decide))
      (g 2 4 5 0 (by decide)) (g 2 5 0 4 (by decide)) using 1
    ac_rfl
  obtain ⟨G,hg⟩ := h
  refine ⟨(K 1).symm.trans G,?_⟩
  change (G ∘ (K 1).symm) '' _ = _
  change K 1 '' _ = _ at k
  rw [image_comp,← k,Homeomorph.image_symm,preimage_image_eq _ (K 1).injective,hg]
end Tame.Direct
-- END ORIGINAL: Removal
end
end

/-! ## Limit -/

section
-- BEGIN ORIGINAL: Limit


@[expose] public section
namespace Tame.Direct
open Set Filter Topology
noncomputable section
lemma closedHit (i j k l m : Fin 6) :
    IsClosed {v : V6 | Hit (v i) (v j) (v k) (v l) (v m)} := by
  let S : Set (V6 × Time × Time × Time × Time) :=
    {q | q.2.2.1.val+q.2.2.2.1.val+q.2.2.2.2.val=1 ∧
      edge (q.1 l) (q.1 m) q.2.1 = q.2.2.1.val • q.1 i + q.2.2.2.1.val • q.1 j + q.2.2.2.2.val • q.1 k}
  have cl : IsClosed S := by
    change IsClosed ({q : V6 × Time × Time × Time × Time | q.2.2.1.val+q.2.2.2.1.val+q.2.2.2.2.val=1} ∩ {q | edge (q.1 l) (q.1 m) q.2.1 = q.2.2.1.val • q.1 i + q.2.2.2.1.val • q.1 j + q.2.2.2.2.val • q.1 k})
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    exact isClosed_eq (by unfold edge; fun_prop) (by fun_prop)
  have eq : {v : V6 | Hit (v i) (v j) (v k) (v l) (v m)} = Prod.fst '' S := by
    ext v
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,a,b,c,ha,hb,hc,n,e⟩
      exact ⟨(v,⟨t,ht⟩,⟨a,ha,by linarith⟩,⟨b,hb,by linarith⟩,⟨c,hc,by linarith⟩),⟨n,e⟩,rfl⟩
    rintro ⟨⟨u,t,a,b,c⟩,⟨n,e⟩,rfl⟩
    exact ⟨_,⟨_,t.property,rfl⟩,_,_,_,a.property.1,b.property.1,c.property.1,n,e⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cl

theorem pierced {v : V6} (tr : TrefoilHexagon v) : Pierced v := by
  have cl : IsClosed {v | Pierced v} := (closedHit 0 1 2 3 4).union (closedHit 0 1 2 4 5)
  by_contra fail
  obtain ⟨w,⟨t,n⟩,g⟩ := denseGP (tr.stable.and (cl.isOpen_compl.eventually_mem fail))
  exact n (piercedGP t g)

lemma forbid {A B C D E : Space} {H : Form} {s : ℝ}
    (a : H A-s<0) (b : H B-s<0) (c : H C-s<0) (d : 0<H D-s) (e : 0<H E-s) :
    ¬ Hit A B C D E := by
  rintro ⟨_,⟨t,⟨l,r⟩,rfl⟩,x,y,z,hx,hy,hz,n,p⟩
  have f := edgeH H s D E t
  rw [p,triH H s _ _ _ n] at f
  have m := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx a.le)
    (mul_nonpos_of_nonneg_of_nonpos hy b.le)) (mul_nonpos_of_nonneg_of_nonpos hz c.le)
  rcases r.eq_or_lt with rfl|lt
  · linarith
  linarith [mul_pos (sub_pos.mpr lt) d,mul_nonneg l e.le]

lemma noSplit {v : V6} (tr : TrefoilHexagon v) {H : Form} {s : ℝ} (ne : H ≠ 0)
    (a : H (v 0)-s ≤ 0) (b : H (v 1)-s ≤ 0) (c : H (v 2)-s ≤ 0)
    (d : 0 ≤ H (v 3)-s) (e : 0 ≤ H (v 4)-s) (f : 0 ≤ H (v 5)-s) : False := by
  obtain ⟨n,hn⟩ : ∃ n, 0 < H n := by
    by_contra! bad
    apply ne
    apply LinearMap.ext; intro x
    have t := bad (-x)
    rw [map_neg] at t
    exact le_antisymm (bad x) (neg_nonpos.mp t)
  let w : ℝ → V6 := fun t i => v i + t • (if i.val < 3 then -n else n)
  have cw : Continuous w := by apply continuous_pi; intro i; unfold w; fun_prop
  have eq : w 0 = v := by funext i; simp [w]
  have lim : Tendsto w (𝓝[>] 0) (𝓝 v) := eq ▸ cw.continuousWithinAt (x:=0) (s:=Ioi 0)
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and (lim.eventually tr.stable)).exists
  have p := mul_pos (show 0<t from ht) hn
  rcases pierced h with u|u
  · apply forbid (H:=H) (s:=s) _ _ _ _ _ u <;>
      norm_num [w,map_smul] <;> linarith
  apply forbid (H:=H) (s:=s) _ _ _ _ _ u <;>
    norm_num [w,map_smul] <;> linarith
end
end Tame.Direct
-- END ORIGINAL: Limit
end
end

/-! ## Alternation -/

section
-- BEGIN ORIGINAL: Alternation


@[expose] public section
namespace Tame.Direct
open Set
def Alt (x y z : ℝ) := (0<x ∧ y<0 ∧ 0<z) ∨ (x<0 ∧ 0<y ∧ z<0)
lemma alt {v : V6} (tr : TrefoilHexagon v) {H : Form} {s : ℝ} (ne : H ≠ 0)
    (a : H (v 0)-s=0) (b : H (v 1)-s=0) (c : H (v 2)-s=0) :
    Alt (H (v 3)-s) (H (v 4)-s) (H (v 5)-s) := by
  have aux (G : Form) (q : ℝ) (nz : G ≠ 0)
      (u : G (v 0)-q=0) (w : G (v 1)-q=0) (x : G (v 2)-q=0) :
      (0 ≤ G (v 3)-q → G (v 4)-q < 0) ∧ (0 ≤ G (v 5)-q → G (v 4)-q < 0) := by
    constructor
    · intro d; by_contra! e
      rcases le_total 0 (G (v 5)-q) with f|f
      · exact noSplit tr nz u.le w.le x.le d e f
      exact noSplit (tr.rotate 5) nz f u.le w.le x.ge d e
    intro f; by_contra! e
    rcases le_total 0 (G (v 3)-q) with d|d
    · exact noSplit tr nz u.le w.le x.le d e f
    exact noSplit (tr.rotate 1) nz w.le x.le d e f u.ge
  have p := aux H s ne a b c
  have n := aux (-H) (-s) (neg_ne_zero.mpr ne) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  simp only [LinearMap.neg_apply] at n
  rcases le_total 0 (H (v 3)-s) with d|d
  · have e := p.1 d
    exact .inl ⟨lt_of_not_ge fun h => by linarith [n.1 (by linarith)],e,
      lt_of_not_ge fun h => by linarith [n.2 (by linarith)]⟩
  have e := n.1 (by linarith)
  exact .inr ⟨lt_of_not_ge fun h => by linarith [p.1 h],by linarith,
    lt_of_not_ge fun h => by linarith [p.2 h]⟩

lemma disjointEdges {v : V6} (tr : TrefoilHexagon v) (i j : Fin 6)
    (ne : i ≠ j ∧ i ≠ j+1 ∧ i+1 ≠ j ∧ i+1 ≠ j+1) {p : Space}
    (a : p ∈ L (v i) (v (i+1))) (b : p ∈ L (v j) (v (j+1))) : False := by
  have f (k : Fin 6) (e : p ∈ L (v k) (v (k+1))) :
      ∃ x, polygonMap v x = p ∧ (x.1=k ∨ x.1=k+1) := by
    obtain ⟨s,⟨l,r⟩,rfl⟩ := e
    rcases r.eq_or_lt with rfl|lt
    · rw [edge_one]; exact ⟨_,polygonMap_vertices _ _,.inr rfl⟩
    exact ⟨(k,⟨s,l,lt⟩),rfl,.inl rfl⟩
  obtain ⟨x,rfl,h⟩ := f i a
  obtain ⟨y,e,g⟩ := f j b
  have eq := tr.1 e
  subst y
  rcases h with u|u <;> rcases g with t|t
  · exact ne.1 (u.symm.trans t)
  · exact ne.2.1 (u.symm.trans t)
  · exact ne.2.2.1 (u.symm.trans t)
  exact ne.2.2.2 (u.symm.trans t)

lemma spanTest {A B C D : Space}
    (h : ∀ (H : Form) (s : ℝ), H ≠ 0 → H A-s=0 → H B-s=0 → H C-s=0 → H D-s=0 → False) :
    Basis4 A B C D := by
  unfold Basis4
  by_contra bad
  obtain ⟨H,ne,sub⟩ := (Submodule.span ℝ {B-A,C-A,D-A}).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
  have f (x : Space) (m : x-A ∈ ({B-A,C-A,D-A} : Set Space)) : H x-H A=0 := by
    rw [← map_sub]
    exact sub (Submodule.subset_span m)
  exact h H (H A) ne (sub_self _) (f _ (by simp)) (f _ (by simp)) (f _ (by simp))

lemma proper {v : V6} (tr : TrefoilHexagon v) {t a b c : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : a+b+c=1)
    (e : edge (v 3) (v 4) t = a • v 0 + b • v 1 + c • v 2) :
    0<a ∧ 0<c ∧ 0<t ∧ t<1 ∧ Basis4 (v 0) (v 1) (v 3) (v 4) := by
  have ap : 0<a := by
    apply ha.lt_of_ne
    rintro rfl
    apply disjointEdges tr 1 3 (by decide) _ ⟨t,ht,rfl⟩
    refine ⟨c,⟨hc,by linarith⟩,?_⟩
    rw [show (3:Fin 6)+1=4 by decide,e,zero_smul,zero_add,edge,show 1-c=b by linarith] <;> rfl
  have cp : 0<c := by
    apply hc.lt_of_ne
    rintro rfl
    apply disjointEdges tr 0 3 (by decide) _ ⟨t,ht,rfl⟩
    refine ⟨b,⟨hb,by linarith⟩,?_⟩
    rw [show (3:Fin 6)+1=4 by decide,e,zero_smul,add_zero,edge,show 1-b=a by linarith] <;> rfl
  have eq (H : Form) (s : ℝ) := (edgeH H s (v 3) (v 4) t).symm.trans
    ((congrArg (fun p => H p-s) e).trans (triH H s _ _ _ n))
  have sp : Basis4 (v 0) (v 1) (v 3) (v 4) := by
    apply spanTest
    intro H s ne A B D E
    have z := eq H s
    rw [A,B,D,E] at z
    have C := (mul_eq_zero.mp (show c*(H (v 2)-s)=0 by linarith)).resolve_left cp.ne'
    rcases alt tr ne A B C with g|g <;> linarith [g.1]
  have g : Basis4 (v 0) (v 1) (v 2) (v 3) := by
    apply spanTest
    intro H s ne A B C D
    rcases alt tr ne A B C with q|q <;> linarith [q.1]
  obtain ⟨H,s,A,B,C,D⟩ := heights g 0 0 0 1
  have ne : H ≠ 0 := by rintro rfl; simp at A D; linarith
  have z := eq H s
  rw [A,B,C,D] at z
  refine ⟨ap,cp,ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_,sp⟩
  · rintro rfl; linarith
  rintro rfl
  rcases alt tr ne A B C with q|q <;> linarith [q.2.1]
end Tame.Direct
-- END ORIGINAL: Alternation
end
end

/-! ## Cut Geometry -/

section
-- BEGIN ORIGINAL: CutGeometry


@[expose] public section
namespace Tame.Hull
open Set Triangle Model
noncomputable section

/-- A single pair of points works for all planes meeting the closed segment. -/
def Witness (v : Six) (P Q : Space) : Prop :=
  P ≠ Q ∧ ∀ (H : Space →ₗ[ℝ] ℝ) (s : ℝ), H ≠ 0 →
    (H P-s)*(H Q-s) ≤ 0 → Good (fun i => H (v i)-s)

private theorem nonflat {v : Six}
    (sp : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤)
    {H : Space →ₗ[ℝ] ℝ} (ne : H ≠ 0) (s : ℝ)
    (flat : ∀ i, H (v i)-s = 0) : False := by
  have eq (i) := sub_eq_zero.mp (flat i)
  have sub : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} ≤ LinearMap.ker H := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> simp [LinearMap.mem_ker,eq]
  rw [sp] at sub
  exact ne (LinearMap.ext fun x => sub (Submodule.mem_top (x := x)))

def mix (a b : ℝ) (X Y : Space) := (a+b)⁻¹ • (a • X + b • Y)

theorem mix_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X Y : Space) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) :
    a*(H X-s)+b*(H Y-s) = (a+b)*(H (mix a b X Y)-s) := by
  simp only [mix,map_smul,map_add,smul_eq_mul]
  rw [mul_sub (a+b),← mul_assoc,mul_inv_cancel₀ (add_pos ha hb).ne']
  ring

private theorem distinct {A U V W Z : Space} {a u z w r b : ℝ}
    (sp : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (hr : 0 < r) (hb : 0 < b)
    (norm : -u+z+w-a = 1)
    (ev : V = point A U W Z (u,z,w,a)) :
    mix w z W Z ≠ mix r b U V := by
  let m := (w+z)⁻¹
  let n := (r+b)⁻¹
  have em : m*(w+z) = 1 := inv_mul_cancel₀ (add_pos hw hz).ne'
  have en : n*(r+b) = 1 := inv_mul_cancel₀ (add_pos hr hb).ne'
  have one : coeff A U W Z (mix w z W Z) = (0,m*z,m*w,0) := by
    apply coeff_unique sp
    · change -(0:ℝ)+m*z+m*w-0=1
      linarith
    · simp only [point,mix,m]; module
  have two : coeff A U W Z (mix r b U V) = (n*(b*u-r),n*b*z,n*b*w,n*b*a) := by
    apply coeff_unique sp
    · change -(n*(b*u-r))+n*b*z+n*b*w-n*b*a=1
      linear_combination n*b*norm + en
    · rw [ev]
      simp only [point,mix,n]; module
  intro same
  rw [same,two] at one
  have bad : n*b*a = 0 := congrArg (fun x : Coeff => x.2.2.2) one
  exact (mul_pos (mul_pos (inv_pos.mpr (add_pos hr hb)) hb) ha).ne' bad

set_option maxHeartbeats 1200000 in
theorem geometric_witness {v : Six} {a u w z b c x y : ℝ}
    (sp : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤)
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) (ht : 0<b*w-a*y) : ∃ P Q, Witness v P Q := by
  refine ⟨_,_,distinct sp ha hz hw hu hb nv ev.symm,?_⟩
  intro H s ne meet
  let h (i : Fin 6) := H (v i)-s
  let p := w*h 3 + z*h 4
  let q := (b*u-a*c)*h 1 + b*h 2
  have red : h 2 = -u*h 1+z*h 4+w*h 3-a*h 0 := by
    simpa only [ev] using (value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nv)
  have blue : h 5 = -c*h 1+x*h 4+y*h 3-b*h 0 := by
    simpa only [ed] using (value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nd)
  apply signs (h := h) (p := p) (q := q) (mul_pos ha hb) hb (mul_pos ha hc)
    hu hw hz hr (div_pos hw ha) hb zero_lt_one (div_pos ht ha)
  · unfold p q
    linear_combination b*red
  · rfl
  · rfl
  · unfold p q
    field_simp
    linear_combination a*w*blue - b*w*red
  · exact nonflat sp ne s
  · unfold p q h
    rw [mix_val hw hz,mix_val hu hb,mul_mul_mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (add_pos hw hz) (add_pos hu hb)).le meet
end
end Tame.Hull
-- END ORIGINAL: CutGeometry
end
end

/-! ## Minors -/

section
-- BEGIN ORIGINAL: Minors


@[expose] public section
namespace Tame.Direct
open Set Triangle Model
lemma lastSign {v : V6} (tr : TrefoilHexagon v) {H : Form} {s : ℝ}
    (u : H (v 1)-s=0) (r : H (v 2)-s=0) (w : 0<H (v 3)-s) (z : H (v 4)-s=0)
    (hit : Hit (v 3) (v 4) (v 5) (v 1) (v 2)) : H (v 5)-s<0 := by
  by_contra! pos
  obtain ⟨_,⟨t,ht,rfl⟩,i,j,k,hi,hj,hk,n,eq⟩ := hit
  have h := edgeH H s (v 1) (v 2) t
  rw [eq,triH H s _ _ _ n,u,r,z] at h
  have e : i = 0 := by
    by_contra bad
    linarith [mul_nonneg hk pos,mul_pos (hi.lt_of_ne (Ne.symm bad)) w]
  apply disjointEdges tr 1 4 (by decide) ⟨t,ht,rfl⟩
  refine ⟨k,⟨hk,by linarith⟩,?_⟩
  change edge (v 4) (v 5) k = edge (v 1) (v 2) t
  rw [eq,e,zero_smul,zero_add,edge,show 1-k=j by linarith]

set_option maxHeartbeats 1500000 in
lemma minors {v : V6} (tr : TrefoilHexagon v) {a u w z b c x y : ℝ}
    (sp : Basis4 (v 0) (v 1) (v 3) (v 4))
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (_hw : 0<w) (hz : 0<z) :
    0<b ∧ 0<c ∧ 0<b*u-a*c ∧ 0<y*z-w*x ∧ 0<b*w-a*y := by
  have test (A U W Z : ℝ) :
      ∃ (H : Form) (s : ℝ), H (v 0)-s=A ∧ H (v 1)-s=U ∧ H (v 3)-s=W ∧ H (v 4)-s=Z ∧
        H (v 2)-s= -u*U+z*Z+w*W-a*A ∧ H (v 5)-s= -c*U+x*Z+y*W-b*A := by
    obtain ⟨H,s,h,k,l,m⟩ := heights sp A U W Z
    refine ⟨H,s,h,k,l,m,?_,?_⟩
    · rw [← ev,value_of_point H s nv,h,k,l,m]
    rw [← ed,value_of_point H s nd,h,k,l,m]
  have hb : 0<b := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test 1 0 0 0
    have ne : H ≠ 0 := by rintro rfl; simp at A U; linarith
    by_contra! bad
    exact noSplit (tr.rotate 1) ne U.le (show H (v 2)-s ≤ 0 by linarith) W.le Z.ge
      (show 0 ≤ H (v 5)-s by linarith) (show 0 ≤ H (v 0)-s by linarith)
  have hu : 0<b*u-a*c := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test (-u) a 0 0
    have ne : H ≠ 0 := by rintro rfl; simp at W U; linarith
    have h : H (v 2)-s=0 := by linarith
    have g : Alt (H (v 5)-s) (H (v 0)-s) (H (v 1)-s) := alt (tr.rotate 2) ne h W Z
    rcases g with q|q <;> linarith [q.1,q.2.2]
  have hc : 0<c := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test c (-b) 0 0
    have ne : H ≠ 0 := by rintro rfl; simp at W U; linarith
    have h : H (v 5)-s=0 := by linarith
    have g : Alt (H (v 0)-s) (H (v 1)-s) (H (v 2)-s) := alt (tr.rotate 3) ne W Z h
    rcases g with q|q <;> linarith [q.1,q.2.1]
  have hr : 0<y*z-w*x := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test 0 0 z (-w)
    have ne : H ≠ 0 := by rintro rfl; simp at A W; linarith
    have h : H (v 2)-s=0 := by linarith
    rcases alt tr ne A U h with q|q <;> linarith [q.1,q.2.2]
  refine ⟨hb,hc,hu,hr,?_⟩
  have hit : Hit (v 3) (v 4) (v 5) (v 0) (v 1) ∨ Hit (v 3) (v 4) (v 5) (v 1) (v 2) :=
    pierced (tr.rotate 3)
  rcases hit with h|h
  · obtain ⟨H,s,A,U,W,Z,V,D⟩ := test 1 1 0 0
    obtain ⟨_,⟨t,_,rfl⟩,i,j,k,_,_,hk,n,eq⟩ := h
    have f := edgeH H s (v 0) (v 1) t
    rw [eq,triH H s _ _ _ n,A,U,W,Z] at f
    linarith [mul_nonpos_of_nonneg_of_nonpos hk (show H (v 5)-s ≤ 0 by linarith)]
  obtain ⟨H,s,A,U,W,Z,V,D⟩ := test w 0 a 0
  have r := lastSign tr U (by linarith) (by linarith) Z h
  linarith
end Tame.Direct
-- END ORIGINAL: Minors
end
end

/-! ## Arbitrary -/

section
-- BEGIN ORIGINAL: Arbitrary


@[expose] public section
namespace Tame.Direct
open Triangle Model Hull Set

lemma orient {v : V6} (tr : TrefoilHexagon v) (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    ∃ P Q, Witness v P Q := by
  obtain ⟨_,⟨t,ht,rfl⟩,i,j,k,hi,hj,hk,n,e⟩ := hit
  obtain ⟨ip,kp,tp,tl,sp⟩ := proper tr ht hi hj hk n e
  let a := i/k
  let u := j/k
  let z := t/k
  let w := (1-t)/k
  have ha := div_pos ip kp
  have hw := div_pos (sub_pos.mpr tl) kp
  have hz := div_pos tp kp
  have nv : Normal (u,z,w,a) := by
    change -(j/k)+t/k+(1-t)/k-i/k=1
    field_simp
    linarith
  have ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2 := by
    have f : k • v 2 = edge (v 3) (v 4) t - (i • v 0 + j • v 1) := by rw [e]; abel
    calc
      _ = k⁻¹ • (edge (v 3) (v 4) t - (i • v 0 + j • v 1)) := by
        simp only [point,u,z,w,a,div_eq_mul_inv,edge]; module
      _ = v 2 := by rw [← f,inv_smul_smul₀ kp.ne']
  have nd := coeff_normal (v 0) (v 1) (v 3) (v 4) (v 5)
  have ed := point_coeff (X:=v 5) sp
  generalize coeff (v 0) (v 1) (v 3) (v 4) (v 5) = d at nd ed
  obtain ⟨c,x,y,b⟩ := d
  obtain ⟨hb,hc,hu,hr,ht'⟩ := minors tr sp nv nd ev ed ha hw hz
  exact geometric_witness sp nv nd ev ed ha hb hc hw hz hu hr ht'

/-- Every embedded hexagon ambiently isotopic to either torus trefoil
has a nondegenerate segment certified by its six vertices alone. -/
theorem arbitrary_hexagon {v : V6} (tr : TrefoilHexagon v) : ∃ P Q, Witness v P Q := by
  rcases pierced tr with h|h
  · exact orient tr h
  have r : Hit (v 2) (v 1) (v 0) (v 5) (v 4) := by
    obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := h
    rw [Lrev] at l
    exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩
  obtain ⟨P,Q,ne,g⟩ := orient (tr.reverse.rotate 4) r
  refine ⟨P,Q,ne,?_⟩
  intro H s nz m
  apply unlabel (h:=fun i => H (v i)-s) (f:=fun i => -(i+4)) _ (g H s nz m)
  right; intro i; simp only [neg_add,zero_add]

#print axioms arbitrary_hexagon
end Tame.Direct
-- END ORIGINAL: Arbitrary
end
end

/-! ## Hex Angles -/

section
-- BEGIN ORIGINAL: HexAngles


@[expose] public section
namespace Tame.Curvature
open InnerProductGeometry Real Tame.Direct Tame.Triangle
noncomputable section
def turn6 (v : V6) : ℝ :=
  ∑ i : Fin 6, angle (v (i+1)-v i) (v (i+2)-v (i+1))

private theorem sideForms {v : V6} (tr : TrefoilHexagon v) (i : Fin 6) :
    ∃ F : Form, F (v (i+1)-v i)=0 ∧ F (v (i+2)-v (i+1))=0 ∧
      F (v (i+3)-v (i+2))≠0 := by
  let u := v (i+1)-v i
  let w := v (i+2)-v (i+1)
  let f : Bool → Space := fun b => if b then u else w
  let M := Submodule.span ℝ (Set.range f)
  have small : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have h := finrank_le_of_span_eq_top (R:=ℝ) (v:=f) e
    norm_num [Space,finrank_euclideanSpace] at h
  obtain ⟨F,nz,h⟩ := M.exists_le_ker_of_lt_top small
  have a : F u=0 := h (Submodule.subset_span ⟨true,rfl⟩)
  have b : F w=0 := h (Submodule.subset_span ⟨false,rfl⟩)
  refine ⟨F,a,b,?_⟩
  dsimp [u,w] at a b
  rw [map_sub] at a b ⊢
  have p := alt (tr.rotate i) (s:=F (v i)) nz (by simp)
    (by simpa [add_comm] using a) (by simpa [add_comm] using (show F (v (i+2))-F (v i)=0 by linarith))
  simp only [add_comm (3:Fin 6) i] at p
  rcases p with ⟨q,_,_⟩|⟨q,_,_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem angles_model {v : V6} (tr : TrefoilHexagon v) {a u w z b c x y : ℝ}
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) : 4*π < turn6 v := by
  let d (i : Fin 6) := v (i+1)-v i
  let l := b+(b*u-a*c)
  let B := b+c
  let g := y*z-w*x+w
  let D := z+w
  let r := l • d 0 + B • d 1
  have lp : 0<l := add_pos hb hu
  have Bp : 0<B := add_pos hb hc
  have gp : 0<g := add_pos hr hw
  have Dp : 0<D := add_pos hz hw
  change -u+z+w-a=1 at nv
  change -c+x+y-b=1 at nd
  have ez : z=1+a+u-w := by linarith
  have ex : x=1+b+c-y := by linarith
  have eq1 : r = g • d 3 + D • d 4 := by
    change l • (v 1-v 0)+B • (v 2-v 1) = g • (v 4-v 3)+D • (v 5-v 4)
    rw [←ev,←ed]
    simp only [point,l,B,g,D]
    rw [ez]; try rw [ex]
    module
  have A : a • (-r) = ((b*u-a*c)*D) • d 1 + (l*D) • d 2 + (l*z) • d 3 := by
    change a • (-(l • (v 1-v 0)+B • (v 2-v 1))) =
      ((b*u-a*c)*D) • (v 2-v 1) + (l*D) • (v 3-v 2) + (l*z) • (v 4-v 3)
    rw [←ev]
    simp only [point,l,B,D]
    rw [ez]; try rw [ex]
    module
  have yp : 0<y := by
    have e : y*D=g+w*B := by dsimp [D,g,B]; rw [ex]; ring
    exact pos_of_mul_pos_left (e.symm ▸ add_pos gp (mul_pos hw Bp)) Dp.le
  have C : y • (-r) = (B*(y*z-w*x)) • d 4 + (g*B) • d 5 + (g*c) • d 0 := by
    rw [eq1]
    change y • (-(g • (v 4-v 3)+D • (v 5-v 4))) =
      (B*(y*z-w*x)) • (v 5-v 4) + (g*B) • (v 0-v 5) + (g*c) • (v 1-v 0)
    rw [←ed]
    simp only [point,g,B,D]
    rw [ez]; try rw [ex]
    module
  obtain ⟨F,f1,f2,f3⟩ := sideForms tr 1
  obtain ⟨G,g0,g1,g2⟩ := sideForms tr 0
  obtain ⟨J,j4,j5,j0⟩ := sideForms tr 4
  obtain ⟨M,m3,m4,m5⟩ := sideForms tr 3
  have dn (i : Fin 6) : d i≠0 := sub_ne_zero.mpr (fun h =>
    (show i+1 ≠ i by fin_cases i <;> decide) (vertices_distinct tr.1 h))
  have h1 := roundChain (mul_pos hu Dp) (mul_pos lp Dp) (mul_pos lp hz) ha A F G f1 f2 f3 g1 g2 (dn 1)
  have h2 := roundChain (mul_pos Bp hr) (mul_pos gp Bp) (mul_pos gp hc) yp C J M j4 j5 j0 m4 m5 (dn 4)
  have rn : r ≠ 0 := by
    intro e
    have h := congrArg F A
    change F (a • (-r)) = F (_ • d 1 + _ • d 2 + _ • d 3) at h
    change F (d 1)=0 at f1
    change F (d 2)=0 at f2
    change F (d 3)≠0 at f3
    simp [e,map_add,map_smul,smul_eq_mul,f1,f2,lp.ne',hz.ne',f3] at h
  have t1 := splitAngle lp.le Bp.le zero_lt_one rn (show (1:ℝ) • r = _ by rw [one_smul])
  have t2 := splitAngle gp.le Dp.le zero_lt_one rn (show (1:ℝ) • r = _ by rw [one_smul]; exact eq1)
  unfold turn6
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.zero_eta,Fin.succ_zero_eq_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 4*π < angle (d 0) (d 1) + (angle (d 1) (d 2) + (angle (d 2) (d 3) + (angle (d 3) (d 4) + (angle (d 4) (d 5) + angle (d 5) (d 0)))))
  linarith only [h1,h2,t1,t2]
end
end Tame.Curvature
-- END ORIGINAL: HexAngles
end
end

/-! ## Cone Angles -/

section
-- BEGIN ORIGINAL: ConeAngles


@[expose] public section
namespace Tame.Curvature
open Real InnerProductGeometry Tame.Direct Tame.Triangle Tame.Hull
noncomputable section
def visual6 (v : V6) (o : Space) : ℝ :=
  ∑ i : Fin 6, angle (v i-o) (v (i+1)-o)

set_option maxHeartbeats 1000000 in
lemma alternating_rays {d : Fin 6 → Space} {r : Space} (nz : r ≠ 0)
    {a b c e f g h j A B C D : ℝ}
    (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) (e0 : 0≤e)
    (f0 : 0≤f) (g0 : 0≤g) (h0 : 0≤h) (j0 : 0≤j)
    (A0 : 0<A) (B0 : 0<B) (C0 : 0<C) (D0 : 0<D)
    (eq0 : A • (-r) = a • d 0 + b • d 1)
    (eq1 : B • r = c • d 1 + e • d 2)
    (eq3 : C • (-r) = f • d 3 + g • d 4)
    (eq4 : D • r = h • d 4 + j • d 5)
    (strict : angle r (d 3) < angle r (d 2) + angle (d 2) (d 3)) :
    4*π < ∑ i : Fin 6, angle (d i) (d (i+1)) := by
  have s0 := splitAngle a0 b0 A0 (neg_ne_zero.mpr nz) eq0
  have s1 := splitAngle c0 e0 B0 nz eq1
  have s3 := splitAngle f0 g0 C0 (neg_ne_zero.mpr nz) eq3
  have s4 := splitAngle h0 j0 D0 nz eq4
  have h1 := angle_le_angle_add_angle (-r) (d 1) r
  have h2 := angle_le_angle_add_angle r (d 3) (-r)
  have h3 := angle_le_angle_add_angle (-r) (d 4) r
  have h4 := angle_le_angle_add_angle r (d 5) (-r)
  have h4b := angle_le_angle_add_angle (d 5) (d 0) (-r)
  rw [angle_neg_self_of_ne_zero nz] at h1 h3
  rw [angle_self_neg_of_ne_zero nz] at h2 h4
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 4*π < angle (d 0) (d 1) + (angle (d 1) (d 2) + (angle (d 2) (d 3) + (angle (d 3) (d 4) + (angle (d 4) (d 5) + angle (d 5) (d 0)))))
  linarith only [s0,s1,s3,s4,h1,h2,h3,h4,h4b,strict]

set_option maxHeartbeats 2000000 in
theorem cone_model {v : V6} {a u w z b c x y : ℝ}
    (sp : Basis4 (v 0) (v 1) (v 3) (v 4))
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) (ht : 0<b*w-a*y) :
    ∃ o : Space, (∀ i, v i ≠ o) ∧ 4*π < visual6 v o := by
  let l := b*u-a*c
  let P := mix w z (v 3) (v 4)
  let Q := mix l b (v 1) (v 2)
  let o := (1/2:ℝ) • (P+Q)
  let r := (1/2:ℝ) • (Q-P)
  let d (i : Fin 6) := v i-o
  have lp : 0<l := hu
  have pe : (w+z) • P = w • v 3 + z • v 4 := by
    simp only [P,mix,smul_smul,mul_inv_cancel₀ (add_pos hw hz).ne',one_smul]
  have qe : (l+b) • Q = l • v 1 + b • v 2 := by
    simp only [Q,mix,smul_smul,mul_inv_cancel₀ (add_pos lp hb).ne',one_smul]
  have pn : P ≠ Q := by
    intro eq
    have pco : coeff (v 0) (v 1) (v 3) (v 4) P = (0,z/(w+z),w/(w+z),0) := by
      apply coeff_unique sp
      · change -(0:ℝ)+z/(w+z)+w/(w+z)-0=1
        field_simp; ring
      · simp only [point,P,mix,div_eq_mul_inv]; module
    have qco : coeff (v 0) (v 1) (v 3) (v 4) Q =
        ((b*u-l)/(l+b),b*z/(l+b),b*w/(l+b),b*a/(l+b)) := by
      apply coeff_unique sp
      · change -((b*u-l)/(l+b))+b*z/(l+b)+b*w/(l+b)-b*a/(l+b)=1
        field_simp [(add_pos lp hb).ne']
        change -u+z+w-a=1 at nv
        nlinarith [nv]
      · dsimp [Q]; rw [←ev]; simp only [point,mix,div_eq_mul_inv]; module
    rw [eq,qco] at pco
    have zero := congrArg (fun t : Coeff => t.2.2.2) pco
    exact (div_pos (mul_pos hb ha) (add_pos hu hb)).ne' zero
  have rn : r ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr pn.symm)
  have p : (w+z) • (-r) = w • d 3 + z • d 4 := by
    calc
      _ = (w+z) • P - (w+z) • o := by dsimp [o,r]; module
      _ = _ := by rw [pe]; dsimp [d]; module
  have q : (l+b) • r = l • d 1 + b • d 2 := by
    calc
      _ = (l+b) • Q - (l+b) • o := by dsimp [o,r]; module
      _ = _ := by rw [qe]; dsimp [d]; module
  have norms : b*(w+z)-(l+b)=b*a+a*c := by
    change -u+z+w-a=1 at nv
    dsimp [l]; nlinarith [nv]
  have red : (b*a) • d 0 + (a*c) • d 1 = b • ((w+z) • (-r)) - (l+b) • r := by
    rw [p,q]
    dsimp [d]
    rw [←ev]
    simp only [point,l]
    have norm := nv
    change -u+z+w-a=1 at norm
    have ez : z=1+a+u-w := by linarith
    rw [ez]
    module
  have blue : (a*(y*z-w*x)) • d 4 + (a*w) • d 5 =
      w • ((l+b) • r) - (b*w-a*y) • ((w+z) • (-r)) := by
    rw [p,q]
    dsimp [d]; rw [←ev,←ed]
    simp only [point,l]
    change -u+z+w-a=1 at nv
    change -c+x+y-b=1 at nd
    have ez : z=1+a+u-w := by linarith
    have ex : x=1+b+c-y := by linarith
    rw [ez,ex]
    module
  obtain ⟨F,s,f0,f1,f3,f4⟩ := heights sp (-c) b 0 0
  obtain ⟨G,t,g0,g1,g3,g4⟩ := heights sp 0 0 z (-w)
  have f2 : F (v 2)-s = -l := by
    rw [←ev,value_of_point F s nv,f0,f1,f3,f4]; dsimp [l]; ring
  have g2 : G (v 2)-t = 0 := by
    rw [←ev,value_of_point G t nv,g0,g1,g3,g4]; ring
  have g5 : G (v 5)-t = y*z-w*x := by
    rw [←ed,value_of_point G t nd,g0,g1,g3,g4]; ring
  have fp : F P-s=0 := by
    have e := mix_val hw hz (v 3) (v 4) F s
    rw [f3,f4] at e
    exact (mul_eq_zero.mp (by linarith only [e] : (w+z)*(F P-s)=0)).resolve_left (add_pos hw hz).ne'
  have fq : F Q-s=0 := by
    have e := mix_val lp hb (v 1) (v 2) F s
    rw [f1,f2] at e
    exact (mul_eq_zero.mp (by nlinarith only [e] : (l+b)*(F Q-s)=0)).resolve_left (add_pos lp hb).ne'
  have gp : G P-t=0 := by
    have e := mix_val hw hz (v 3) (v 4) G t
    rw [g3,g4] at e
    exact (mul_eq_zero.mp (by nlinarith only [e] : (w+z)*(G P-t)=0)).resolve_left (add_pos hw hz).ne'
  have gq : G Q-t=0 := by
    have e := mix_val lp hb (v 1) (v 2) G t
    rw [g1,g2] at e
    exact (mul_eq_zero.mp (by nlinarith only [e] : (l+b)*(G Q-t)=0)).resolve_left (add_pos lp hb).ne'
  have fo : F o=s := by dsimp [o]; simp only [map_smul,map_add,smul_eq_mul]; linarith only [fp,fq]
  have go : G o=t := by dsimp [o]; simp only [map_smul,map_add,smul_eq_mul]; linarith only [gp,gq]
  have fr : F r=0 := by dsimp [r]; simp only [map_smul,map_sub,smul_eq_mul]; linarith only [fp,fq]
  have gr : G r=0 := by dsimp [r]; simp only [map_smul,map_sub,smul_eq_mul]; linarith only [gp,gq]
  have fd (i) : F (d i)=F (v i)-s := by dsimp only [d]; rw [map_sub,fo]
  have gd (i) : G (d i)=G (v i)-t := by dsimp only [d]; rw [map_sub,go]
  have dn (i : Fin 6) : d i≠0 := by
    intro eq
    have ff := congrArg F eq
    have gg := congrArg G eq
    rw [fd,map_zero] at ff
    rw [gd,map_zero] at gg
    fin_cases i
    · exact (neg_ne_zero.mpr hc.ne') (f0.symm.trans ff)
    · exact hb.ne' (f1.symm.trans ff)
    · exact (neg_ne_zero.mpr lp.ne') (f2.symm.trans ff)
    · exact hz.ne' (g3.symm.trans gg)
    · exact (neg_ne_zero.mpr hw.ne') (g4.symm.trans gg)
    · exact hr.ne' (g5.symm.trans gg)
  refine ⟨o,fun i => sub_ne_zero.mp (dn i),?_⟩
  apply alternating_rays rn (mul_pos hb ha).le (mul_pos ha hc).le lp.le hb.le hw.le hz.le (mul_pos ha hr).le (mul_pos ha hw).le
    (add_pos (mul_pos hb (add_pos hw hz)) (add_pos lp hb)) (add_pos lp hb) (add_pos hw hz)
    (add_pos (mul_pos hw (add_pos lp hb)) (mul_pos ht (add_pos hw hz)))
  · rw [red]; module
  · exact q
  · exact p
  · rw [blue]; module
  exact strict_angle F G fr (by rw [fd,f3]) (by rw [fd,f2]; exact neg_ne_zero.mpr lp.ne')
    gr (by rw [gd,g3]; exact hz.ne')
end
end Tame.Curvature
-- END ORIGINAL: ConeAngles
end
end
