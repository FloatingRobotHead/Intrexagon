module

public import Intrexagon.Projective
public import Intrexagon.Signs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
open Minor Matrix
noncomputable section

def mark (x z y : ℝ) : Row := ![1,x,z,y]
def eye : Row := ![0,0,1,0]
def off : Row := ![0,0,0,1]

def planarMinor (A B C : Row) := triple (A 0) (A 1) (A 3)
  (B 0) (B 1) (B 3) (C 0) (C 1) (C 3)

theorem by_height (A B C D : Row) :
    volume A B C D =
      A 2 * planarMinor B C D - B 2 * planarMinor A C D + C 2 * planarMinor A B D - D 2 * planarMinor A B C := by
  let R : Rows := ![A,B,C,D,A,B]
  change volume (R 0) (R 1) (R 2) (R 3) = _
  rw [← four,m,Matrix.det_succ_column _ 2,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:ℝ)^2*A 2*planarMinor B C D + (-1:ℝ)^3*B 2*planarMinor A C D +
    (-1:ℝ)^4*C 2*planarMinor A B D + (-1:ℝ)^5*D 2*planarMinor A B C = _
  norm_num [sub_eq_add_neg]

def interp (θ c d : ℝ) := (1-θ)*d+θ*c

structure Setup (θ ρ a b c d : ℝ) : Prop where
  left : 0 < θ
  mid : θ < ρ
  right : ρ < 1
  above : interp θ c d < b
  below : a < interp ρ c d

structure First (θ ρ a b c d α β γ ν : ℝ) : Prop where
  lower : β < interp θ γ ν
  upper : interp ρ γ ν < α
  gap : (α-interp ρ γ ν)*(b-interp θ c d) < (interp θ γ ν-β)*(interp ρ c d-a)

structure Second (θ ρ α β γ ν : ℝ) : Prop where
  lower : β < interp θ γ ν
  upper : α < interp ρ γ ν
  gap : (1-θ)*(interp ρ γ ν-α) < (1-ρ)*(interp θ γ ν-β)

def firstRows (θ ρ a b c d α β γ ν : ℝ) : Rows :=
  ![mark ρ a α,mark θ b β,off,mark 1 c γ,mark 0 d ν,eye]
def secondRows (θ ρ a b c d α β γ ν : ℝ) : Rows :=
  ![mark ρ a α,off,mark θ b β,mark 1 c γ,mark 0 d ν,eye]

variable {θ ρ a b c d α β γ ν : ℝ}

def baseline (c d γ ν : ℝ) : Row →ₗ[ℝ] Row :=
  let proj (i : Fin 4) : Row →ₗ[ℝ] ℝ := LinearMap.proj i
  let line (u v : ℝ) := (proj 0 - proj 1).smulRight v + (proj 1).smulRight u
  LinearMap.pi ![proj 0, proj 1, proj 2 - line c d, proj 3 - line γ ν]

theorem baseline_mark (c d γ ν x z y : ℝ) :
    baseline c d γ ν (mark x z y) = mark x (z-interp x c d) (y-interp x γ ν) := by
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem baseline_infty (c d γ ν s t : ℝ) : baseline c d γ ν ![0,0,s,t] = ![0,0,s,t] := by
  have zero (x a b : ℝ) : x-((0-0)*a+0*b) = x := by simp
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,zero s d c,zero t ν γ⟩

private theorem readings (θ ρ G H R U : ℝ) :
    minors (firstRows θ ρ (-H) G 0 0 U (-R) 0 0) =
      (-R,-U,-(R*H-U*G),-1,-(1-θ),-θ,-G,-(1-ρ),-(ρ-θ)) ∧
    minors (secondRows θ ρ (-H) G 0 0 U (-R) 0 0) =
      (1,-U,H,R,1-θ,θ,G,(1-ρ)*R-(1-θ)*(-U),ρ-θ) := by
  simp [minors,base,four,firstRows,secondRows]
  simp [by_height,planarMinor,triple,mark,off,eye]
  repeat' apply And.intro
  all_goals ring

private theorem normalize (θ ρ a b c d α β γ ν : ℝ) :
    let R := interp θ γ ν - β
    let U := α - interp ρ γ ν
    let G := b - interp θ c d
    let H := interp ρ c d - a
    (Test (firstRows θ ρ (-H) G 0 0 U (-R) 0 0) → Test (firstRows θ ρ a b c d α β γ ν)) ∧
    (Test (secondRows θ ρ (-H) G 0 0 U (-R) 0 0) → Test (secondRows θ ρ a b c d α β γ ν)) := by
  intro R U G H
  let F := baseline c d γ ν
  have eye' : F eye = eye := baseline_infty c d γ ν 1 0
  have off' : F off = off := baseline_infty c d γ ν 0 1
  have a' : F (mark ρ a α) = mark ρ (-H) U := by rw [neg_sub]; exact baseline_mark ..
  have b' : F (mark θ b β) = mark θ G (-R) := by rw [neg_sub]; exact baseline_mark ..
  have c' : F (mark 1 c γ) = mark 1 0 0 := by simp [F,baseline_mark,interp]
  have d' : F (mark 0 d ν) = mark 0 0 0 := by simp [F,baseline_mark,interp]
  constructor <;> intro h
  · apply h.pull F (fun _ => 1) (fun _ => one_pos)
    simp only [one_smul,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨a'.symm,b'.symm,off'.symm,c'.symm,d'.symm,eye'.symm⟩
  apply h.pull F (fun _ => 1) (fun _ => one_pos)
  simp only [one_smul,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨a'.symm,off'.symm,b'.symm,c'.symm,d'.symm,eye'.symm⟩

theorem First.test (p : Setup θ ρ a b c d) (u : First θ ρ a b c d α β γ ν) :
    Test (firstRows θ ρ a b c d α β γ ν) := by
  apply (normalize θ ρ a b c d α β γ ν).1
  apply test_expansion (-1) (readings θ ρ (b-interp θ c d) (interp ρ c d-a)
    (interp θ γ ν-β) (α-interp ρ γ ν)).1 <;> rw [neg_one_mul,neg_neg]
  exacts [sub_pos.mpr u.lower,sub_pos.mpr u.upper,sub_pos.mpr u.gap,one_pos,
    sub_pos.mpr (p.mid.trans p.right),p.left,sub_pos.mpr p.above,sub_pos.mpr p.right,sub_pos.mpr p.mid]

theorem Second.test (p : Setup θ ρ a b c d) (u : Second θ ρ α β γ ν) :
    Test (secondRows θ ρ a b c d α β γ ν) := by
  apply (normalize θ ρ a b c d α β γ ν).2
  apply test_expansion 1 (readings θ ρ (b-interp θ c d) (interp ρ c d-a)
    (interp θ γ ν-β) (α-interp ρ γ ν)).2 <;> simp only [one_mul,neg_sub]
  exacts [one_pos,sub_pos.mpr u.upper,sub_pos.mpr p.below,
    sub_pos.mpr u.lower,sub_pos.mpr (p.mid.trans p.right),p.left,sub_pos.mpr p.above,
    sub_pos.mpr u.gap,sub_pos.mpr p.mid]

end
end Tame.Placed

end
