module

public import Intrexagon.Signs
public import Intrexagon.Placed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Minor Placed Matrix Filter Topology
noncomputable section

abbrev Pt := ℝ × ℝ
def det (u v : Pt) := u.1*v.2-u.2*v.1
end
end Tame.Chord

namespace Tame.Graph
open Chord
noncomputable section

def form (a b : ℝ) : Pt →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

theorem form_apply (a b : ℝ) (u : Pt) : form a b u = a * u.1 + b * u.2 := rfl

end
end Tame.Graph

namespace Tame.Chord
open Minor Placed Matrix Filter Topology
noncomputable section

theorem det_turn (B X : Pt) : det B X = -det X B := by
  rw [det,det,neg_sub,mul_comm X.2,mul_comm X.1]

theorem det_form (P V : Pt) : det P V = Graph.form V.2 (-V.1) P := by
  rw [Graph.form_apply,neg_mul,← sub_eq_add_neg,mul_comm V.2,mul_comm V.1]
  rfl

theorem det_right_form (V P : Pt) : det V P = Graph.form (-V.2) V.1 P := by
  rw [Graph.form_apply,neg_mul,add_comm,← sub_eq_add_neg]
  rfl

theorem det_scale (B X : Pt) (u : ℝ) : det (u • B) X = u*det B X := by
  rw [det_form,det_form B,map_smul]
  rfl

theorem det_self (X : Pt) : det X X = 0 := by simp [det,mul_comm]

theorem det_mix {U X D : Pt} {a b : ℝ} (e : U = a • X + b • D) :
    -det U D = a * det D X ∧ det U X = b * det D X := by
  have pair (Y : Pt) : det U Y = a * det X Y + b * det D Y := by
    rw [e,det_form,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← det_form,← det_form]
  rw [pair D,pair X,det_self,det_self,mul_zero,mul_zero,zero_add,add_zero,det_turn X,mul_neg,neg_neg]
  exact ⟨rfl,rfl⟩

theorem det_sub_base (A B C D : Pt) :
    det (A-B) D = det (A-C) D - det (B-C) D := by
  rw [det_form,det_form,det_form,← map_sub,sub_sub_sub_cancel_right]

theorem det_sub_target (A B C D : Pt) :
    det D (A-B) = det D (A-C) - det D (B-C) := by
  rw [det_right_form,det_right_form,det_right_form,← map_sub,sub_sub_sub_cancel_right]

theorem expand_det (V Y W : Pt) : det Y W • V + det V Y • W = det V W • Y := by
  apply Prod.ext <;> simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem det_corner (A B C : Pt) : det (A-B) (C-B) = -det (A-C) (B-C) := by
  rw [det_turn,det_form,map_sub,neg_sub,← map_sub,← det_form,det_turn (B-C),
    det_sub_base A B C,det_self,sub_zero]

theorem det_cycle (A B C : Pt) : det (A-B) (C-B) = det (C-A) (B-A) := by
  rw [det_turn,det_corner,neg_neg]

def row (u : Pt) (a : ℝ) := mark u.1 a u.2

def f (B C D : Pt) := det (B-C) (D-C)
def s (X C D : Pt) := -det (X-C) (D-C)
def t (B X C : Pt) := det (B-C) (X-C)
def q (B X C D : Pt) := f B C D + s X C D - t B X C
def r (B X C D : Pt) (b x c d : ℝ) :=
  x*f B C D + b*s X C D - d*t B X C - c*q B X C D

structure Cross (B X C D : Pt) (b x c d : ℝ) : Prop where
  above : 0 < f B C D * r B X C D b x c d
  first : 0 < f B C D * s X C D
  second : 0 < f B C D * t B X C
  third : 0 < f B C D * q B X C D

def Inside (X C D U : Pt) :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ U = α • (X-C) + β • (D-C)

def model (B X C D U : Pt) (a b x c d ε : ℝ) : Rows :=
  ![row (C + ε • U) a,row B b,row X x,row C c,row D d,eye]

variable {B X C D U : Pt} {a b x c d ε : ℝ}

theorem q_area (B X C D : Pt) : q B X C D = det (B-X) (D-X) := by
  rw [q,f,s,t,det_sub_target D X C,det_sub_base B X C,det_sub_base B X C (X-C),
    det_self,sub_zero,sub_eq_add_neg (det (B-C) (D-C))]

theorem tri_area (A B C : Pt) (a b c : ℝ) :
    planarMinor (row A a) (row B b) (row C c) = -det (A-B) (C-B) := by
  simp [planarMinor,row,mark,triple,Tame.Chord.det]
  ring

theorem eye_split (A B C : Pt) (a b c : ℝ) :
    volume (row A a) (row B b) (row C c) eye = det (A-B) (C-B) ∧
    volume (row A a) (row B b) eye (row C c) = -det (A-B) (C-B) := by
  have z (X Y : Row) : planarMinor X Y eye = 0 ∧ planarMinor X eye Y = 0 := by
    simp [planarMinor,eye,triple]
  simp [by_height,tri_area,z]
  simp [eye]

theorem volume_r (B X C D : Pt) (b x c d : ℝ) :
    volume (row B b) (row X x) (row C c) (row D d) = r B X C D b x c d := by
  rw [by_height,tri_area,tri_area,tri_area,tri_area,det_corner B X C,r,q_area,s,t,f]
  simp only [neg_neg,mul_neg,sub_neg_eq_add]
  rw [add_comm (-(_ * _)),← sub_eq_add_neg,sub_right_comm]
  rfl

theorem expansion (B X C D U : Pt) (a b x c d ε : ℝ) :
    let l := -det U (D-C)
    let m := -det U (B-C)
    let n := det U (X-C)
    minors (model B X C D U a b x c d ε) =
      (f B C D,ε*l,
        (c-a)*f B C D + ε*((d-c)*m-(b-c)*l),
        s X C D,t B X C,q B X C D,r B X C D b x c d,ε*n,t B X C - ε*(n+m)) := by
  simp [minors,base,model,four,eye_split,volume_r]
  refine ⟨rfl,det_scale _ _ _,?_,rfl,?_,(q_area _ _ _ _).symm,?_,?_⟩
  · simp only [r,q,f,s,t,add_sub_cancel_left,det_scale]
    ring
  · rw [det_corner,neg_neg]; rfl
  · rw [det_corner,neg_neg,add_sub_cancel_left,det_scale]
  rw [det_corner,neg_neg,← q_area _ _ C, q,f,s,t,t,add_sub_cancel_left,det_scale,
    det_scale,det_turn (X-C)]
  ring

theorem Cross.swap (h : Cross B X C D b x c d) : Cross X B C D x b c d := by
  have g : f X C D = -s X C D := by simp [f,s]
  have p : s B C D = -f B C D := rfl
  have w : t X B C = -t B X C := det_turn _ _
  have u : q X B C D = -q B X C D := by unfold q; rw [g,p,w]; ring
  have v : r X B C D x b c d = -r B X C D b x c d := by
    unfold r; rw [g,p,w,u]; ring
  have pos {x : ℝ} (a : 0 < f B C D*x) : 0 < s X C D * x := by
    rcases mul_pos_iff.mp h.first with ⟨l,m⟩|⟨l,m⟩
    · exact mul_pos m (pos_of_mul_pos_right a l.le)
    exact mul_pos_of_neg_of_neg m (neg_of_mul_pos_right a l.le)
  constructor
  · rw [g,v,neg_mul_neg]; exact pos h.above
  · rw [g,p,neg_mul_neg,mul_comm]; exact h.first
  · rw [g,w,neg_mul_neg]; exact pos h.second
  · rw [g,u,neg_mul_neg]; exact pos h.third

end
end Tame.Chord

namespace Tame.Placed
open Minor Chord
noncomputable section

theorem eye_areas (x y z a b c u v w : ℝ) :
    volume (mark x a u) (mark y b v) (mark z c w) eye =
      (x-y)*(w-v) - (u-v)*(z-y) ∧
    volume (mark x a u) (mark y b v) eye (mark z c w) =
      -((x-y)*(w-v) - (u-v)*(z-y)) :=
  eye_split (x,u) (y,v) (z,w) a b c

theorem four_marks (x y z t a b c d u v w s : ℝ) :
    volume (mark x a u) (mark y b v) (mark z c w) (mark t d s) =
      b*((x-z)*(s-w)-(u-w)*(t-z)) + a*(-((y-z)*(s-w)-(v-w)*(t-z))) -
        d*((x-z)*(v-w)-(u-w)*(y-z)) - c*((x-y)*(s-v)-(u-v)*(t-y)) := by
  have e := volume_r (x,u) (y,v) (z,w) (t,s) a b c d
  rw [r,q_area] at e
  exact e

end
end Tame.Placed

end
