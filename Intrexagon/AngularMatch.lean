module

public import Intrexagon.AngularDensity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s R : ℝ} {V W : Set ℝ}
  {A : Pt} {H U : Set Pt}
variable {g : ℝ → ℝ} {τ σ m : ℝ}

def Approaching (J : Camera) (K : Knot) (t : ℝ) (A : Pt) (τ : ℝ) :=
  ∃ᶠ s in 𝓝 t, depth J K t s ≠ 0 ∧ depth J K t s = τ * |depth J K t s| ∧ proj J K t s = A

theorem Approach.negative (h : Approach J K t A) : Approaching J K t A (-1) :=
  h.mono fun i e => ⟨e.1.ne,by rw [abs_of_neg e.1,neg_one_mul,neg_neg],e.2⟩

theorem approach_positive (h : ∃ᶠ s in 𝓝 t, 0 < depth J K t s ∧ proj J K t s = A) :
    Approaching J K t A 1 :=
  h.mono fun i e => ⟨e.1.ne',by rw [abs_of_pos e.1,one_mul],e.2⟩

theorem Refined.matching (h : Refined J K t g x)
    (n : depth J K t i ≠ 0) (e : proj J K t i = (x,g x))
    (q : depth J K t p < 0) (a : Approaching J K t A τ) (d : ℝ) :
    ∃ᶠ w : ℝ × ℝ × ℝ in 𝓝 (t,i,d), depth J K t w.1 ≠ 0 ∧
      factor J K t p w.1 = τ * |factor J K t p w.1| ∧ proj J K t w.1 = A ∧
      proj J K t w.2.1 = (x + |factor J K t p w.1| *w.2.2, g (x + |factor J K t p w.1| *w.2.2)) := by
  rw [frequently_iff]
  intro U m
  obtain ⟨S,ms,R,mr,v⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨V,mv,W,mw,y⟩ := mem_nhds_prod_iff.mp mr
  obtain ⟨H,mh,c⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h.lift i n e V mv d W mw)
  have ft := faces.mpr q
  have l : Tendsto (fun s => |factor J K t p s|) (𝓝 t) (𝓝 0) := by
    simpa only [id,factor,depth_self,zero_mul,abs_zero] using
      (factor_cont tendsto_const_nhds tendsto_id ft t).abs
  obtain ⟨s,⟨ns,es,ks⟩,u,f,r⟩ := (a.and_eventually (inter_mem ms
    (inter_mem (ft.near tendsto_const_nhds tendsto_id).1 (l.eventually (eventually_mem_set.mpr mh))))).exists
  change front J K p s at f
  have nz : factor J K t p s ≠ 0 := mul_ne_zero ns f.pos.ne'
  obtain ⟨z,w,j,jv,ej⟩ := c (show |factor J K t p s| ∈ H ∩ Ioi 0 from ⟨r,abs_pos.mpr nz⟩)
  have fs : factor J K t p s = τ*|factor J K t p s| := by
    rw [factor,abs_mul,abs_of_pos f.pos,← mul_assoc,← es]
  exact ⟨(s,j,z),v ⟨u,y ⟨jv,w⟩⟩,ns,fs,ks,ej⟩

theorem rescale (z : ℝ) (l : a ≠ 0) (f : a = τ * |a|)
    (e : σ*(a*(A.2-g x)-b*(g (x+|a| *z)-g x)) ≤ m*|a*(A.1-x)-b*((x+|a| *z)-x)|) :
    σ*(τ*(A.2-g x) - b*z*dslope g x (x+|a| *z)) ≤ m*|τ*(A.1-x)-b*z| := by
  have h := sub_smul_dslope g x (x+|a| *z)
  rw [smul_eq_mul,add_sub_cancel_left] at h
  have k : |a*(A.1-x)-b*((x+|a| *z)-x)| = |a| * |τ*(A.1-x)-b*z| := by
    rw [← abs_abs a,← abs_mul,abs_abs]
    congr 1
    linear_combination (A.1-x)*f
  rw [k,← h] at e
  apply le_of_mul_le_mul_left _ (abs_pos.mpr l)
  linarith only [e,congrArg (fun c => σ*c*(A.2-g x)) f]

end
end Tame.Angle

end
