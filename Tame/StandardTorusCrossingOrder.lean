module

public import Tame.StandardTorusLift
public import Tame.TorusLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Set Real
open Tame.OneHole
noncomputable section

private theorem crossing {s t : ℝ} (e : torusScreen s = torusScreen t)
    (lt : sin (3*t) < sin (3*s)) :
    cos (3*s) = 0 ∧ sin (3*s) = 1 ∧ sin (3*t) = -1 ∧
      ((cos (2*s),sin (2*s)) = (-1,0) ∨ (cos (2*s),sin (2*s)) = (1/2,√3/2) ∨
        (cos (2*s),sin (2*s)) = (1/2,-(√3/2))) := by
  obtain ⟨r,d⟩ := screen e
  have six : sin (2*(3*s)) = sin (2*(3*t)) := by
    rw [mul_left_comm,mul_left_comm 2 3 t,sin_three_mul,sin_three_mul,
      show sin (2*s) = sin (2*t) from congrArg Prod.snd d]
  rw [sin_two_mul,sin_two_mul,← r] at six
  have z : cos (3*s) = 0 :=
    (mul_eq_mul_right_iff.mp six).resolve_left (by linarith only [lt])
  have ends (u : ℝ) (c : cos (3*u) = 0) : sin (3*u) = 1 ∨ sin (3*u) = -1 :=
    sq_eq_one_iff.mp (by simpa [c] using sin_sq_add_cos_sq (3*u))
  refine ⟨z,(ends s z).resolve_right (ne_of_gt ((neg_one_le_sin _).trans_lt lt)),
    (ends t (r.symm.trans z)).resolve_left (ne_of_lt (lt.trans_le (sin_le_one _))),?_⟩
  rw [triple_offset] at z
  rcases mul_eq_zero.mp z with a|a
  · have c : cos (2*s) = 1/2 := by linarith
    have u : sin (2*s)^2 = (√3/2)^2 := by
      rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      have g := cos_sq_add_sin_sq (2*s)
      rw [c] at g
      linarith only [g]
    simp only [c,Prod.mk.injEq,true_and]
    exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp u)
  left
  simp [cos_two_mul,sin_two_mul,a]

open Tame.OneHole.Extraction.SideDiagram

private theorem profile_crossing_marks :
    ∀ y : ℝ, |y| = √3/2 →
      triangleUpperHeight (triangleMark (1/2,y)) = 1 ∧
      pentagonUpperHeight (pentagonMark (1/2,y)) = 3 := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  have e : √3/2/√3 = 1/2 := by rw [div_right_comm,div_self h]
  intro y eq
  have sq := (sq_abs y).symm.trans (congrArg (· ^ 2) eq)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with rfl|rfl <;>
    norm_num [triangleMark,pentagonMark,unalignCentered,neg_div,e,
      triangleGauge,pentagonGauge,Prod.smul_mk,triangleUpperHeight,pentagonUpperHeight]

theorem matched_height_isotopy :
    AmbientIsotopic (range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (polygonHeight x)))
      (torusTrefoil true) := by
  apply isotopic_of_torus_height polygonHeight continuous_polygonHeight
  have strict (s t : ℝ) (e : torusScreen s = torusScreen t) (lt : sin (3*t) < sin (3*s)) :
      polygonHeight s - -torusHeight s = polygonHeight t - -torusHeight t := by
    obtain ⟨z,a,b,d⟩ := crossing e lt
    obtain ⟨h,k⟩ := screen e
    have nonneg : 0 ≤ √(3:ℝ)/2 := by positivity
    obtain ⟨tp,pp⟩ := profile_crossing_marks _ (abs_of_nonneg nonneg)
    obtain ⟨tn,pn⟩ := profile_crossing_marks _ ((abs_neg _).trans (abs_of_nonneg nonneg))
    obtain ⟨_,_,ts,ps⟩ := seamMarks
    have rt : 0 < √(3:ℝ)/2 := by positivity
    obtain ⟨c,u⟩ := Prod.mk.inj (phase s)
    obtain ⟨f,v⟩ := Prod.mk.inj (phase t)
    obtain ⟨l,r⟩ := Prod.mk.inj k
    simp only [polygonHeight,branchHeight,torusHeight,c,u,f,v,←l,←r,←h,z,a,b]
    rcases d with g|g|g <;> obtain ⟨m,n⟩ := Prod.mk.inj g <;>
      norm_num [m,n,not_le.mpr rt,rt.le,rt,tp,pp,tn,pn,ts,ps]
  intro s t e
  rcases lt_trichotomy (sin (3*t)) (sin (3*s)) with h|h|h
  · exact strict s t e h
  · obtain ⟨c,u⟩ := Prod.mk.inj (common_phase e h.symm)
    simp only [polygonHeight,branchHeight,torusHeight,c,u,(screen e).2,h]
  exact (strict t s e.symm h).symm

end
end Tame.Diagram.StandardMatch

end
