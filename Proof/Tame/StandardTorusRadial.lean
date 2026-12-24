module

public import Tame.TorusBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.TwoStrand
open Set Filter
open scoped Topology
noncomputable section

def fraction (u : ℝ) : ℝ := min 1 (max 0 u)

def rayMap (a b c d x : ℝ) : ℝ :=
  (c/a) * min x a + (d-c) * fraction ((x-a)/(b-a)) + max 0 (x-b)

theorem rayMap_low {a b c d x : ℝ} (ab : a ≤ b) (xa : x ≤ a) :
    rayMap a b c d x = (c/a)*x := by
  simp [rayMap, fraction, min_eq_left xa, max_eq_left (sub_nonpos.mpr (xa.trans ab)),
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xa) (sub_nonneg.mpr ab))]

theorem rayMap_high {a b c d x : ℝ} (ha : 0<a) (ab : a≤b) (same : a=b → c=d)
    (bx : b≤x) : rayMap a b c d x = d+(x-b) := by
  rcases ab.eq_or_lt with e|e
  · subst b; specialize same rfl; subst d
    simp [rayMap, fraction, min_eq_right bx, max_eq_right (sub_nonneg.mpr bx), ha.ne']
  · have frac : 1 ≤ (x-a)/(b-a) := (one_le_div (sub_pos.mpr e)).mpr (sub_le_sub bx le_rfl)
    simp [rayMap,fraction,min_eq_right (ab.trans bx), max_eq_right (sub_nonneg.mpr bx),
      max_eq_right (zero_le_one.trans frac), min_eq_left frac, ha.ne']

private theorem rayMap_middle {a b c d t : ℝ} (ha : 0<a) (ab : a<b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    rayMap a b c d (a+(b-a)*t) = c+(d-c)*t := by
  have l := le_add_of_nonneg_right (a:=a) (mul_nonneg (sub_nonneg.mpr ab.le) ht.1)
  have u : a+(b-a)*t ≤ b := by
    rw [add_comm,←le_sub_iff_add_le]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ab.le) ht.2
  simp [rayMap,fraction,min_eq_right l,max_eq_left (sub_nonpos.mpr u),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr ab.ne'),ht.1,ht.2,ha.ne']

theorem rayMap_laws {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (ab : a≤b) (cd : c≤d)
    (collapsed : a=b ↔ c=d) (x : ℝ) :
    rayMap c d a b (rayMap a b c d x) = x ∧ rayMap a b a b x = x := by
  by_cases left : x ≤ a
  · have le : c/a*x ≤ c := by
      rw [div_mul_eq_mul_div,div_le_iff₀ ha]
      exact mul_le_mul_of_nonneg_left left hc.le
    rw [rayMap_low ab left, rayMap_low cd le,rayMap_low ab left]
    constructor <;> field_simp
  by_cases right : b ≤ x
  · rw [rayMap_high ha ab collapsed.mp right,
        rayMap_high hc cd collapsed.mpr (le_add_of_nonneg_right (sub_nonneg.mpr right)),
        rayMap_high ha ab id right]
    simp
  have ax := lt_of_not_ge left
  have xb := lt_of_not_ge right
  have h := ax.trans xb
  have k := lt_of_le_of_ne cd (fun e => h.ne (collapsed.mpr e))
  let t := (x-a)/(b-a)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ax.le) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub xb.le le_rfl)⟩
  have e : x=a+(b-a)*t := by simp [t,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  rw [e,rayMap_middle ha h ht,rayMap_middle hc k ht,rayMap_middle ha h ht]
  exact ⟨rfl,rfl⟩

theorem continuous_rayMap {X : Type*} [TopologicalSpace X] {a b c d x : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cd : Continuous d)
    (cx : Continuous x) (ha : ∀ p, 0 < a p) (order : ∀ p, c p ≤ d p)
    (same : ∀ p, a p=b p → c p=d p) :
    Continuous fun p => rayMap (a p) (b p) (c p) (d p) (x p) := by
  unfold rayMap
  apply Continuous.add _ (continuous_const.max (cx.sub cb))
  apply Continuous.add ((cc.div ca (fun p => (ha p).ne')).mul (cx.min ca))
  rw [continuous_iff_continuousAt]
  intro p
  by_cases e : a p = b p
  · have f := same p e
    rw [ContinuousAt]
    simp only [f,sub_self,zero_mul]
    apply squeeze_zero (fun y => mul_nonneg (sub_nonneg.mpr (order y)) (le_min zero_le_one (le_max_left _ _)))
    · intro y
      exact mul_le_of_le_one_right (sub_nonneg.mpr (order y)) (min_le_left _ _)
    · have h := (cd.sub cc).continuousAt (x:=p)
      change Tendsto (fun y => d y-c y) (𝓝 p) (𝓝 (d p-c p)) at h
      simpa only [f,sub_self] using h
  · have k := (cx.sub ca).continuousAt.div (cb.sub ca).continuousAt (sub_ne_zero.mpr (Ne.symm e))
    exact (cd.sub cc).continuousAt.mul (continuousAt_const.min (continuousAt_const.max k))

theorem rayMap_nonneg {a b c d x : ℝ} (ha : 0<a) (hc : 0<c) (cd : c≤d) (hx : 0≤x) :
    0 ≤ rayMap a b c d x := by
  unfold rayMap
  exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hc.le ha.le) (le_min hx ha.le))
    (mul_nonneg (sub_nonneg.mpr cd) (le_min zero_le_one (le_max_left _ _)))) (le_max_left _ _)

theorem rayMap_marks {a b c d : ℝ} (ha : 0<a) (ab : a≤b) (same : a=b → c=d) :
    rayMap a b c d a = c ∧ rayMap a b c d b = d := by
  rw [rayMap_low ab le_rfl,rayMap_high ha ab same le_rfl]
  simp [ha.ne']

def directions : Set Plane := {v | v.1^2+v.2^2=1}

theorem direction_bounds (v : directions) :
    v.val.1 ∈ Icc (-1:ℝ) 1 ∧ v.val.2 ∈ Icc (-1:ℝ) 1 := by
  have h : v.val.1^2+v.val.2^2=1 := v.property
  exact ⟨abs_le.mp <| (sq_le_one_iff_abs_le_one _).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans h.le),
    abs_le.mp <| (sq_le_one_iff_abs_le_one _).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans h.le)⟩

theorem compact_directions : IsCompact directions := by
  have cl : IsClosed directions :=
    isClosed_eq (by fun_prop : Continuous fun v : Plane => v.1^2+v.2^2) continuous_const
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset cl
    (show directions ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 from ?_)
  exact fun v h => direction_bounds ⟨v,h⟩

def radius (p : Plane) := Real.sqrt (p.1^2+p.2^2)

theorem polar (p : Plane) : ∃ u : directions, radius p • u.val = p := by
  by_cases hp : p=0
  · subst p
    exact ⟨⟨(1,0),by norm_num [directions]⟩,by simp [radius]⟩
  have h : radius p ^ 2 = p.1^2+p.2^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have r : radius p ≠ 0 := by
    intro e
    have q := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      (h.symm.trans (sq_eq_zero_iff.mpr e))
    exact hp (Prod.ext (sq_eq_zero_iff.mp q.1) (sq_eq_zero_iff.mp q.2))
  refine ⟨⟨(radius p)⁻¹ • p,?_⟩,smul_inv_smul₀ r _⟩
  change ((radius p)⁻¹*p.1)^2+((radius p)⁻¹*p.2)^2=1
  rw [mul_pow,mul_pow,←mul_add,inv_pow]
  rw [←h,inv_mul_cancel₀ (pow_ne_zero _ r)]

def direction (p : Plane) : directions := (polar p).choose

theorem direction_spec (p : Plane) : radius p • (direction p).val = p := (polar p).choose_spec

def mapPlane (a b c d : directions → ℝ) (p : Plane) : Plane :=
  let u := direction p
  rayMap (a u) (b u) (c u) (d u) (radius p) • u.val

theorem mapPlane_ray {a b c d : directions → ℝ}
    (ha : ∀ u, 0<a u) (ab : ∀ u, a u≤b u) (u : directions) {x : ℝ} (hx : 0≤x) :
    mapPlane a b c d (x • u.val) = rayMap (a u) (b u) (c u) (d u) x • u.val := by
  have r : radius (x • u.val) = x := by
    unfold radius
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,←mul_add,
      show u.val.1^2+u.val.2^2=1 from u.property,mul_one,Real.sqrt_sq hx]
  unfold mapPlane
  simp only [r]
  rcases hx.eq_or_lt with e|e
  · subst x
    simp only [rayMap_low (ab _) (ha _).le,mul_zero,zero_smul]
  have m := direction_spec (x • u.val)
  simp only [r] at m
  have eq : direction (x • u.val)=u := by
    apply Subtype.ext
    simpa only [inv_smul_smul₀ e.ne'] using congrArg (fun y : Plane => x⁻¹ • y) m
  rw [eq]

theorem mapPlane_inverse {a b c d : directions → ℝ}
    (ha : ∀ u, 0<a u) (hc : ∀ u, 0<c u) (ab : ∀ u, a u≤b u) (cd : ∀ u, c u≤d u)
    (collapse : ∀ u, a u=b u ↔ c u=d u) (p : Plane) :
    mapPlane c d a b (mapPlane a b c d p)=p := by
  obtain ⟨u,h⟩ := polar p
  have r : 0 ≤ radius p := Real.sqrt_nonneg _
  conv_lhs => rw [←h]
  rw [mapPlane_ray ha ab u r,mapPlane_ray hc cd u (rayMap_nonneg (ha u) (hc u) (cd u) r),
    (rayMap_laws (ha u) (hc u) (ab u) (cd u) (collapse u) _).1,h]

theorem continuous_mapPlane {a b c d : Time → directions → ℝ}
    (ca : Continuous (Function.uncurry a)) (cb : Continuous (Function.uncurry b))
    (cc : Continuous (Function.uncurry c)) (cd : Continuous (Function.uncurry d))
    (ha : ∀ t u, 0<a t u) (ab : ∀ t u, a t u≤b t u) (order : ∀ t u, c t u ≤ d t u)
    (same : ∀ t u, a t u=b t u → c t u=d t u) :
    Continuous (fun t : Time × Plane => mapPlane (a t.1) (b t.1) (c t.1) (d t.1) t.2) := by
  let _ : CompactSpace directions := isCompact_iff_compactSpace.mp compact_directions
  let f (z : (Time × Plane) × directions) :=
    rayMap (a z.1.1 z.2) (b z.1.1 z.2) (c z.1.1 z.2) (d z.1.1 z.2) (radius z.1.2) • z.2.val
  have j : Continuous (fun z : (Time × Plane) × directions => (z.1.1,z.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have r : Continuous (fun z : (Time × Plane) × directions => radius z.1.2) := by
    unfold radius; fun_prop
  have v : Continuous fun z : (Time × Plane) × directions => z.2.val :=
    continuous_subtype_val.comp continuous_snd
  have cf : Continuous f := (continuous_rayMap (ca.comp j) (cb.comp j) (cc.comp j) (cd.comp j) r
    (fun z => ha z.1.1 z.2) (fun z => order z.1.1 z.2) (fun z => same z.1.1 z.2)).smul v
  rw [continuous_iff_isClosed]
  intro S h
  convert isClosedMap_fst_of_compactSpace _
    ((isClosed_eq (r.smul v) continuous_fst.snd).inter (h.preimage cf)) using 1
  ext z
  constructor
  · intro m
    exact ⟨(z,direction z.2),⟨direction_spec z.2,m⟩,rfl⟩
  rintro ⟨⟨t,u⟩,⟨e,m⟩,rfl⟩
  change radius t.2 • u.val=t.2 at e
  change mapPlane (a t.1) (b t.1) (c t.1) (d t.1) t.2 ∈ S
  rw [←e,mapPlane_ray (ha _) (ab _) u (show 0≤radius t.2 from Real.sqrt_nonneg _)]
  exact m

open Tame.Lift.Chamber (mix mix_lt mix_pos)

private theorem mix_order (t : Time) {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (same : a=b ↔ c=d) :
    mix t a c ≤ mix t b d ∧ (a=b ↔ mix t a c = mix t b d) := by
  rcases hab.eq_or_lt with h|h
  · have k := same.mp h; simp [h,k]
  · have k := lt_of_le_of_ne hcd (fun e => h.ne (same.mpr e))
    have less := mix_lt t h k
    exact ⟨less.le,iff_of_false h.ne less.ne⟩

theorem mapPlane_id (a b : directions → ℝ) (ha : ∀ u, 0<a u)
    (ab : ∀ u, a u≤b u) (p : Plane) : mapPlane a b a b p=p := by
  dsimp only [mapPlane]
  rw [(rayMap_laws (ha (direction p)) (ha (direction p)) (ab (direction p)) (ab (direction p)) Iff.rfl _).2]
  exact direction_spec p

def familyHomeo (f g : Time → Plane → Plane)
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (inv : ∀ t, Function.LeftInverse (g t) (f t))
    (rinv : ∀ t, Function.RightInverse (g t) (f t)) (t : Time) : Plane ≃ₜ Plane where
  toFun := f t
  invFun := g t
  left_inv := inv t
  right_inv := rinv t
  continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := cg.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 400000 in

theorem radial_ambient_motion (a b c d : C(directions,ℝ))
    (ha : ∀ u, 0<a u) (hc : ∀ u, 0<c u) (ab : ∀ u, a u≤b u) (cd : ∀ u, c u≤d u)
    (collapse : ∀ u, a u=b u ↔ c u=d u) (S : Set Space) :
    AmbientIsotopic S ((fun x =>
      liftPoint (mapPlane a b c d (planar x)) (x 2)) '' S) := by
  let c' (t : Time) (u : directions) := mix t (a u) (c u)
  let d' (t : Time) (u : directions) := mix t (b u) (d u)
  have ct : Continuous (Function.uncurry c') := by dsimp [Function.uncurry,c',mix]; fun_prop
  have dt : Continuous (Function.uncurry d') := by dsimp [Function.uncurry,d',mix]; fun_prop
  have hp (t : Time) (u : directions) : 0<c' t u := mix_pos t (ha u) (hc u)
  have law (t : Time) (u : directions) : c' t u ≤ d' t u ∧ (a u=b u ↔ c' t u=d' t u) :=
    mix_order t (ab u) (cd u) (collapse u)
  have mf : Continuous (fun z : Time × Plane => mapPlane a b (c' z.1) (d' z.1) z.2) :=
    continuous_mapPlane (a := fun _ => a) (b := fun _ => b) (c := c') (d := d')
      (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd) ct dt
      (fun _ => ha) (fun _ => ab) (fun t u => (law t u).1) (fun t u => (law t u).2.mp)
  have mi : Continuous (fun z : Time × Plane => mapPlane (c' z.1) (d' z.1) a b z.2) :=
    continuous_mapPlane (c := fun _ => a) (d := fun _ => b) (a := c') (b := d') ct dt
      (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd) hp
      (fun t u => (law t u).1) (fun _ => ab) (fun t u => (law t u).2.mpr)
  let f (t : Time) : Plane → Plane := mapPlane a b (c' t) (d' t)
  let g (t : Time) : Plane → Plane := mapPlane (c' t) (d' t) a b
  have I (t : Time) : Function.LeftInverse (g t) (f t) :=
    mapPlane_inverse (a := a) (b := b) (c := c' t) (d := d' t)
      ha (hp t) ab (fun u => (law t u).1) (fun u => (law t u).2)
  have J (t : Time) : Function.RightInverse (g t) (f t) :=
    mapPlane_inverse (a := c' t) (b := d' t) (c := a) (d := b)
      (hp t) ha (fun u => (law t u).1) ab (fun u => (law t u).2.symm)
  let F := familyHomeo f g mf mi I J
  have start (p : Plane) : F 0 p=p := by
    change mapPlane a b (c' 0) (d' 0) p=p
    have x : c' 0 = a.toFun := by funext v; simp [c',mix]
    have y : d' 0 = b.toFun := by funext v; simp [d',mix]
    rw [x,y]; exact mapPlane_id a b ha ab p
  have finish : ∀ p, F 1 p = mapPlane a b c d p := by
    intro p; change mapPlane a b (c' 1) (d' 1) p=_
    have x : c' 1 = c.toFun := by funext v; simp [c',mix]
    have y : d' 1 = d.toFun := by funext v; simp [d',mix]
    rw [x,y]; rfl
  have result := lift_plane_motion F mf mi start S
  convert result using 2
  congr 1
  rw [finish]

end
end Tame.Diagram.TwoStrand

end
