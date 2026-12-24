module

public import Intrexagon.AngularOpen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s L : ℝ} {F V : Set ℝ} {A : Pt}
  {C H U : Set Pt}
open Turn

variable {J' : Camera} {v : Space}

def coords (J : Camera) (v : Space) : Pt :=
  ((J.L v)⁻¹ * J.X v,(J.L v)⁻¹ * J.Y v)

theorem coords_scale (J : Camera) (n : a ≠ 0) (v : Space) :
    coords J (a • v) = coords J v := by
  simp only [coords,map_smul,smul_eq_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ n]

theorem coords_ct (n : J.L v ≠ 0) : ContinuousAt (coords J) v := by
  have c := J.L.continuous.continuousAt.inv₀ n
  exact (c.mul J.X.continuous.continuousAt).prodMk_nhds (c.mul J.Y.continuous.continuousAt)

structure Basis (J : Camera) where
  iso : Space ≃L[ℝ] Strip
  image : ∀ v, iso v = (-J.L v,J.X v,J.Y v)

def basis (f : Faithful J) : Basis J :=
  ⟨(frame_equiv f).choose,(frame_equiv f).choose_spec⟩

variable (e : Basis J)

def Basis.lift (e : Basis J) (A : Pt) := e.iso.symm (-1,A)
def Basis.change (e : Basis J) (J' : Camera) (A : Pt) := coords J' (e.lift A)

theorem Basis.lift_ct : Continuous e.lift := by
  unfold lift
  fun_prop

theorem Basis.normalize (n : J.L v ≠ 0) :
    e.lift (coords J v) = (J.L v)⁻¹ • v := by
  apply e.iso.injective
  rw [lift,ContinuousLinearEquiv.apply_symm_apply,e.image,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul,inv_mul_cancel₀ n,coords]

theorem Basis.unit (u : J.L v = 1) : e.lift (J.X v,J.Y v) = v := by
  simpa only [coords,u,inv_one,one_mul,one_smul] using e.normalize (show J.L v ≠ 0 by rw [u]; norm_num)

theorem Basis.change_at (J' : Camera) (n : depth J K t i ≠ 0) :
    e.change J' (proj J K t i) = proj J' K t i := by
  change coords J' (e.lift (coords J (ray K t i))) = coords J' (ray K t i)
  rw [e.normalize n]
  exact coords_scale J' (inv_ne_zero n) _

theorem Basis.transfer (s : Spans J H) (n : ∀ x ∈ H, J'.L (e.lift x) ≠ 0) :
    Spans J' (e.change J' '' H) := by
  intro F nf
  obtain ⟨v,u,m,r⟩ := s _ nf
  have z := n _ m
  rw [e.unit u] at z
  refine ⟨(J'.L v)⁻¹ • v,?_,⟨_,m,?_⟩,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ z]
  · rw [change,e.unit u,map_smul,map_smul]
    rfl
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero z) r

theorem Basis.change_ct (n : ∀ x ∈ C, J'.L (e.lift x) ≠ 0) :
    ContinuousOn (e.change J') C :=
  fun _ m => ((coords_ct (n _ m)).comp e.lift_ct.continuousAt).continuousWithinAt

theorem Basis.rich (h : Rich J C) (n : ∀ x ∈ C, J'.L (e.lift x) ≠ 0) :
    Rich J' (e.change J' '' C) := by
  rintro U u ⟨_,w,x,m,rfl⟩
  have t := ((coords_ct (n _ m)).comp e.lift_ct.continuousAt) (u.mem_nhds w)
  obtain ⟨V,v,o,l⟩ := mem_nhds_iff.mp t
  obtain ⟨H,s,k,g⟩ := h V o ⟨x,l,m⟩
  refine ⟨_,?_,k.image _ ((e.change_ct n).mono (s.trans inter_subset_right)),
    e.transfer g (fun i mi => n _ (s mi).2)⟩
  rintro _ ⟨x,b,rfl⟩
  exact ⟨v (s b).1,mem_image_of_mem _ (s b).2⟩

theorem Approach.change (h : Approach J K t (proj J K t p)) (f : Faithful J)
    (n : depth J K t p < 0) (u : depth J' K t p < 0) :
    Approach J' K t (proj J' K t p) := by
  apply h.mono
  rintro i ⟨z,w⟩
  have g := (basis f).normalize (v := ray K t i) z.ne
  change (basis f).lift (proj J K t i) =
    (depth J K t i)⁻¹ • ray K t i at g
  rw [w] at g
  have g' := ((basis f).normalize (v := ray K t p) n.ne).symm.trans g
  have y := congrArg J'.L g'
  simp only [map_smul,smul_eq_mul] at y
  have d : 0 < (depth J K t i)⁻¹ * depth J' K t i :=
    (mul_pos_of_neg_of_neg (inv_lt_zero.mpr n) u).trans_eq y
  refine ⟨neg_of_mul_pos_right d (inv_lt_zero.mpr z).le,?_⟩
  rw [← (basis f).change_at J' z.ne,← (basis f).change_at J' n.ne,w]

end
end Tame.Angle

end
