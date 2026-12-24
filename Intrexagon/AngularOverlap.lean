module

public import Intrexagon.AngularCommon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b c d k x y z u v w r s : ℝ} {F V W : Set ℝ} {A B : Pt} {C U : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X : Pt}
open Engulf

def Descends (F : Axis) (U : Set Pt) : Prop :=
  ∀ X ∈ closure U, ∀ d : ℝ, 0 < d → X - d • F.axis ∈ U

def ReachesSide (C : Set Pt) (A : Pt) (U : Set Pt) :=
  ∃ s : ℝ, s ≠ 0 ∧ ∀ W ∈ 𝓝 A, ∀ᶠ B in 𝓝[C] A,
    ∃ a : ℝ, a < 0 ∧ A + (a*s) • (B-A) ∈ W ∩ closure U

theorem Shows.signed (h : F.Shows C A) (n : d ≠ 0) :
    ∃ᶠ B in 𝓝[C] A, 0 < d * F.col (B-A) := by
  have l : Tendsto (fun x => F.col A + x*d) (𝓝[>] (0:ℝ)) (𝓝 (F.col A)) := by
    simpa only [id,zero_mul,add_zero] using (((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const d).const_add (F.col A))
  apply (h.along.comp l).frequently
  refine (eventually_mem_set.mpr self_mem_nhdsWithin).frequently.mono ?_
  intro x a
  change 0 < x at a
  rw [Function.comp_apply,col_sub,on_line,add_sub_cancel_left]
  rw [mul_left_comm]; exact mul_pos a (mul_self_pos.mpr n)

theorem Agrees.point (h : F.Agrees G C A) (f : F.Shows C A)
    (m : A ∈ C) (t : ReachesSide C A U) (n : d ≠ 0) :
    ∃ᶠ X in 𝓝 A, X ∈ closure U ∧ d*F.col (X-A) < 0 ∧ d*G.col (X-A) < 0 := by
  obtain ⟨V,v,q⟩ := h
  obtain ⟨s,hs,t⟩ := t
  have nd := mul_ne_zero n hs
  rw [frequently_iff]
  intro W w
  obtain ⟨B,z,r,a,b,x,y⟩ := ((f.signed nd).and_eventually (inter_mem v (t W w))).exists
  have k : B ≠ A := by rintro rfl; rw [col_sub,sub_self,mul_zero] at z; exact lt_irrefl _ z
  have u := q B r A (mem_of_mem_nhdsWithin m v) k
  have g : 0 < (d*s) * G.col (B-A) := by
    apply pos_of_mul_pos_right _ z.le
    rw [mul_mul_mul_comm]; exact mul_pos (mul_self_pos.mpr nd) u
  refine ⟨_,x,y,?_,?_⟩ <;>
    rw [col_sub,col_add,add_sub_cancel_left,mul_assoc a s,mul_left_comm d a,← mul_assoc d s]
  · exact mul_neg_of_neg_of_pos b z
  exact mul_neg_of_neg_of_pos b g

theorem axis_ne (F : Axis) : F.axis ≠ 0 :=
  smul_ne_zero F.sign (fun e => F.nz (congrArg Prod.snd e))

theorem Agrees.parallel (h : F.Agrees G C A) (f : F.Shows C A)
    (m : A ∈ C) (e : F.col G.axis = 0) : ∃ r : ℝ, 0 < r ∧ F.axis = r • G.axis := by
  obtain ⟨r,g⟩ := along_of_det G.axis_ne e
  obtain ⟨V,v,l⟩ := h
  obtain ⟨X,n,x⟩ := (f.near.and_eventually (eventually_mem_set.mpr v)).exists
  have d := l A (mem_of_mem_nhdsWithin m v) X x n
  have b : F.col (A-X) = r * G.col (A-X) := by
    rw [col,col,g,det_right_form,map_smul,smul_eq_mul,← det_right_form]
  rw [b,mul_assoc] at d
  exact ⟨r,pos_of_mul_pos_left d (mul_self_nonneg _),g⟩

theorem joint_point {V : Set Pt} (f : F.Descends U) (g : G.Descends V)
    (x : X ∈ closure U) (m : A ∈ closure V) (n : F.col G.axis ≠ 0)
    (p : F.col G.axis * F.col (X-A) < 0) (q : F.col G.axis * G.col (X-A) < 0) :
    A + (F.col (X-A) / F.col G.axis) • G.axis ∈ U ∩ V := by
  have neg (r : ℝ) (l : F.col G.axis * r < 0) : 0 < -(r/F.col G.axis) := by
    rw [neg_pos,div_neg_iff,← mul_neg_iff,mul_comm]
    exact l
  have t := Section.resolve (C := A) (V := G.axis) (W := F.axis) n X
  have b : det G.axis (X-A) = - G.col (X-A) := det_turn _ _
  have e : A + (F.col (X-A) / F.col G.axis) • G.axis =
      X - (-(G.col (X-A)/F.col G.axis)) • F.axis := by
    rw [b,neg_div] at t
    exact eq_sub_of_add_eq t
  refine ⟨e.symm ▸ f X x _ (neg _ q),?_⟩
  simpa only [neg_smul,sub_neg_eq_add] using g A m _ (neg _ p)

theorem Agrees.overlap {V : Set Pt} (h : F.Agrees G C A) (f : F.Shows C A)
    (m : A ∈ C) (t : ReachesSide C A U) (l : F.Descends U) (r : G.Descends V)
    (u : A ∈ closure U) (v : A ∈ closure V) : Overlap U V A := by
  apply mem_closure_iff_frequently.mpr
  by_cases n : F.col G.axis = 0
  · obtain ⟨c,p,e⟩ := h.parallel f m n
    have ct : Tendsto (fun d : ℝ => A-d • F.axis) (𝓝[>] 0) (𝓝 A) := by
      simpa using (((tendsto_id.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).smul_const F.axis).const_sub A)
    apply ct.frequently
    refine (eventually_mem_set.mpr self_mem_nhdsWithin).frequently.mono fun d a =>
      ⟨l _ u _ a,?_⟩
    rw [e,smul_smul]
    exact r _ v _ (mul_pos a p)
  have ct : Continuous (fun X : Pt => A + (F.col (X-A)/F.col G.axis) • G.axis) :=
    continuous_const.add (((F.col_ct.comp (continuous_id.sub continuous_const)).div_const _).smul
      continuous_const)
  have y := ct.tendsto A
  rw [sub_self,show F.col 0 = 0 by simp [col,det],zero_div,zero_smul,add_zero] at y
  apply y.frequently
  exact (h.point f m t n).mono fun _ a => joint_point l r a.1 v n a.2.1 a.2.2

end Axis
end
end Tame.Angle

end
