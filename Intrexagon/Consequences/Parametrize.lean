module

public import Intrexagon.Consequences.Round
public import Intrexagon.Consequences.Projection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Recover the trefoil parameter from the quotient of the two unit directions.
Their exponents are 3 and 2, whose difference is 1. -/
namespace IndependentWeave
open Set Real
noncomputable section

def cis (t : ℝ) := Complex.exp (↑t * Complex.I)
lemma size (t) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
lemma powers (t : ℝ) (n : ℕ) : cis (n*t) = cis t ^ n := by
  unfold cis
  rw [← Complex.exp_nat_mul]
  push_cast; ring_nf
lemma phase {a : ℂ} (h : ‖a‖ = 1) : cis a.arg = a := by
  simpa [h,cis] using Complex.norm_mul_exp_arg_mul_I a
def tor (t : ℝ) : Sphere3 := ⟨(3*cis (2*t),4*cis (3*t)),by norm_num [norm_mul,size]⟩
def ringPt (t : ℝ) : Sphere3 := ⟨(5*cis t,0),by norm_num [norm_mul,size]⟩

lemma tor_set : range tor = knot := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    have a : cis (2*t) = cis t ^ 2 := by simpa using powers t 2
    have b : cis (3*t) = cis t ^ 3 := by simpa using powers t 3
    change ‖3 * cis (2*t)‖ = 3 ∧ dir (3*cis (2*t))^3 = dir (4*cis (3*t))^2
    norm_num [dir,norm_mul,size]
    rw [a,b]; ring
  rintro ⟨h,e⟩
  have k : ‖p.val.2‖ = 4 := by nlinarith [p.property,norm_nonneg p.val.2]
  let a := dir p.val.1
  let b := dir p.val.2
  have ha : ‖a‖ = 1 := by norm_num [a,dir,h]
  have hb : ‖b‖ = 1 := by norm_num [b,dir,k]
  have an : a ≠ 0 := by intro eq; simp [eq] at ha
  let t := (b/a).arg
  have u : cis t = b/a := phase (by simp [ha,hb])
  have aa : cis (2*t) = a := by
    rw [show cis (2*t) = cis t ^ 2 by simpa using powers t 2,u,div_pow]
    change a^3 = b^2 at e
    rw [← e]; field_simp
  have bb : cis (3*t) = b := by
    rw [show cis (3*t) = cis t ^ 3 by simpa using powers t 3,pow_succ,
      ← show cis (2*t) = cis t ^ 2 by simpa using powers t 2,aa,u]
    field_simp
  refine ⟨t,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change 3 * cis (2*t) = _
    rw [aa]; norm_num [a,dir,h]; ring
  change 4 * cis (3*t) = _
  rw [bb]; norm_num [b,dir,k]; ring

lemma ring_set : range ringPt = rim := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩; rfl
  intro h
  change p.val.2 = 0 at h
  have a := p.property
  rw [h,norm_zero] at a
  have k : ‖p.val.1‖ = 5 := by nlinarith [norm_nonneg p.val.1]
  refine ⟨p.val.1.arg,Subtype.ext (Prod.ext ?_ h.symm)⟩
  change 5 * cis _ = _
  simpa [k,cis] using Complex.norm_mul_exp_arg_mul_I p.val.1

end
