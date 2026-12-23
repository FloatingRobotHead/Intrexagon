module

public import Intrexagon.Consequences.Turns
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Stereographic coordinates for the sphere of radius five. The gap from the pole
is the common denominator. Mathlib supplies uniqueness of one-point compactification. -/

namespace IndependentWeave
open Set Topology Real
noncomputable section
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
  have mk : Continuous (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := by
    have e : (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) = fun p => ↑p.1 + ↑p.2 * Complex.I := by
      funext p; exact (Complex.re_add_im _).symm
    rw [e]; fun_prop
  apply Continuous.subtype_mk
  exact (mk.comp ((dc.mul (continuous_apply 0)).prodMk (dc.mul (continuous_apply 1)))).prodMk
    (mk.comp ((continuous_const.sub dc).prodMk (dc.mul (continuous_apply 2))))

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
lemma back {p : Sphere3} (h : p ≠ pole) : space.symm p = ↑(proj p) :=
  space.symm_apply_eq.mpr (redo p h).symm

end
