module

public import Intrexagon.AngularWorld
public import Intrexagon.RadialDust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D V : Set ℝ}
  {A B : Pt} {C H : Set Pt}
open Radial Graph
variable {O : Pt} {Q : Set D}

theorem Spans.pair (s : Spans J H) (f : Faithful J) (O : Pt) :
    ∃ X ∈ H, ∃ Y ∈ H, det (X-O) (Y-O) ≠ 0 := by
  obtain ⟨X,x,z⟩ := s.vary f 0 1 O.1
  have u : X.1 ≠ O.1 := by simpa [shear] using z
  obtain ⟨Y,y,d⟩ := s.avoid f (a := -(X.2-O.2)) (Or.inr (sub_ne_zero.mpr u))
    (-(X.2-O.2)*O.1 + (X.1-O.1)*O.2)
  refine ⟨X,x,Y,y,?_⟩
  intro bad
  apply d
  simp only [det,Prod.fst_sub,Prod.snd_sub] at bad
  linear_combination bad

theorem Viewing.slope_changes (v : Viewing J K t D C) (o : IsOpen Q) (m : Q.Nonempty)
    (n : ∀ q ∈ Q, (proj J K t q).1 ≠ O.1) :
    ∃ a b, a < b ∧ Icc a b ⊆ slope O '' ((fun q : D => proj J K t q) '' Q) := by
  obtain ⟨V,u,r,y⟩ := v.cover.open_part o m
  obtain ⟨H,s,c,k⟩ := v.rich.part u r
  have sub : H ⊆ (fun q : D => proj J K t q) '' Q := by
    intro x mx
    obtain ⟨j,h,rfl⟩ := s mx
    obtain ⟨p,z,rfl⟩ := y h
    exact ⟨p,z,rfl⟩
  have g : ∀ x ∈ H, x.1 ≠ O.1 := by
    intro x i
    obtain ⟨j,a,rfl⟩ := sub i
    exact n j a
  obtain ⟨A,e,B,w,y⟩ := k.pair v.faithful O
  have l : slope O B ≠ slope O A := by
    intro h
    have eq := (div_eq_div_iff (sub_ne_zero.mpr (g B w)) (sub_ne_zero.mpr (g A e))).mp h
    exact y (sub_eq_zero.mpr ((mul_comm _ _).trans eq))
  have i := c.image (slope O) fun x h => (slope_ct (g x h)).continuousWithinAt
  have z := mem_image_of_mem (slope O) e
  have t := mem_image_of_mem (slope O) w
  rcases l.lt_or_gt with a|a
  · exact ⟨_,_,a,(i.Icc_subset t z).trans (image_mono sub)⟩
  exact ⟨_,_,a,(i.Icc_subset z t).trans (image_mono sub)⟩

theorem read_slope (n : depth J K t p < 0) (u : depth J K t i < 0)
    (d : J.L (ray K p i) ≠ 0) :
    ((proj J K p i).1 ≠ (proj J K t p).1 ↔ (proj J K t i).1 ≠ (proj J K t p).1) ∧
    slope (proj J K t p) (proj J K p i) = slope (proj J K t p) (proj J K t i) := by
  have h : proj J K p i = proj J K t p + factor J K t p i • (proj J K t i - proj J K t p) :=
    Prod.ext (read_coord J.X n.ne u.ne d) (read_coord J.Y n.ne u.ne d)
  have z : factor J K t p i ≠ 0 := mul_ne_zero u.ne (inv_ne_zero d)
  rw [h]
  simp only [Radial.slope,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
    Prod.snd_sub,smul_eq_mul,add_sub_cancel_left,mul_div_mul_left _ _ z,ne_eq,add_eq_left,
    mul_eq_zero,z,false_or,sub_eq_zero,and_self]

end
end Tame.Angle

end
