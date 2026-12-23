module

public import Intrexagon.Consequences.Parametrize
public import Intrexagon.Consequences.Radial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Transport an alleged straightening through the one-point compactification.
The resulting homeomorphism of complements contradicts the action on three sheets. -/

open Set Real
namespace IndependentIntrexagon.Direct
noncomputable section
open IndependentWeave hiding coord

lemma rim_image : space.symm '' rim =
    (fun p : Space => (↑(coord p) : OnePoint Plane3)) '' roundCircle := by
  rw [← ring_set,roundCircle,← range_comp,← range_comp]
  apply congrArg range
  funext t
  have h : ringPt t ≠ pole := by
    intro e
    have := congrArg (fun p : Sphere3 => p.val.2) e
    norm_num [ringPt,pole] at this
  simp only [Function.comp_apply,back h]
  congr 1
  change proj (ringPt t) = ![cos t,sin t,0]
  funext i
  fin_cases i <;> simp [proj,gap,ringPt,cis,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

lemma tor_image : space.symm '' knot =
    (fun p : Space => (↑((coord.trans radial) p) : OnePoint Plane3)) '' torusTrefoil false := by
  rw [← tor_set,torusTrefoil,← range_comp,← range_comp]
  apply congrArg range
  funext t
  have offp : tor t ≠ pole := by
    intro e
    have := congrArg (fun p : Sphere3 => ‖p.val.1‖) e
    norm_num [tor,pole,norm_mul,size] at this
  simp only [Function.comp_apply,back offp]
  congr 1
  let r := 2+cos (3*t)
  have l : 1 ≤ r := by unfold r; linarith [neg_one_le_cos (3*t)]
  have h : r ≤ 3 := by unfold r; linarith [cos_le_one (3*t)]
  have p : 0 < r := by linarith
  let V : Plane3 := ![r*cos (2*t),r*sin (2*t),sin (3*t)]
  have er : radxy V = r := by
    change √((r*cos (2*t))^2+(r*sin (2*t))^2) = r
    rw [show (r*cos (2*t))^2+(r*sin (2*t))^2 = r^2 by
      linear_combination r^2 * Real.cos_sq_add_sin_sq (2*t),Real.sqrt_sq p.le]
  change proj (tor t) = scale (k (clip (radxy V))) (j (clip (radxy V))) V
  rw [er,show clip r = r by simp [clip,min_eq_right h,max_eq_right l]]
  have d : 13-4*r = 5-4*cos (3*t) := by unfold r; ring
  have hd : 0 < 5-4*cos (3*t) := by linarith [cos_le_one (3*t)]
  funext i
  have re (u) : (cis u).re = cos u := Complex.exp_ofReal_mul_I_re u
  have im (u) : (cis u).im = sin u := Complex.exp_ofReal_mul_I_im u
  fin_cases i <;> simp [proj,gap,tor,re,im,scale,k,j,d,V] <;> field_simp

theorem obstruction (m : Bool) : ¬ ∃ H : Space ≃ₜ Space, H '' torusTrefoil m = roundCircle := by
  rintro ⟨H,h⟩
  let F := AffineHexagon.mirrorHomeomorph m
  have e : F '' torusTrefoil false = torusTrefoil m := by
    change AffineHexagon.mirrorPoint m '' torusTrefoil false = _
    simpa using AffineHexagon.mirror_torus m false
  let G := (coord.trans radial).symm.trans (F.trans (H.trans coord))
  let B := space.symm.trans (G.onePointCongr.trans space)
  have eq : B '' knot = rim := by
    apply Set.image_injective.mpr space.symm.injective
    rw [← image_comp,show space.symm ∘ B = G.onePointCongr ∘ space.symm by
      funext x; simp [B],image_comp,tor_image,rim_image,← image_comp]
    have funEq : G.onePointCongr ∘ (fun p : Space => (↑((coord.trans radial) p) : OnePoint Plane3)) =
        (fun p : Space => (↑(coord p) : OnePoint Plane3)) ∘ H ∘ F := by
      funext x
      change (↑(G ((coord.trans radial) x)) : OnePoint Plane3) = ↑(coord (H (F x)))
      simp [G]
    rw [funEq,image_comp,image_comp,e,h]
  exact different ((B.image knotᶜ).trans (Homeomorph.setCongr (by rw [B.image_compl,eq])))

end
