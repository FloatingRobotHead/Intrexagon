module

public import Tame.StandardTorusRadial
public import Tame.StandardTorusTarget
public import Tame.StandardTorusGaugeOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Real Set TwoStrand
noncomputable section

def alignCentered (p : Plane) : Plane :=
  (2*(p.1+p.2), √3*(p.2-p.1))

def unalignCentered (v : Plane) : Plane :=
  ((v.1/2-v.2/√3)/2,(v.1/2+v.2/√3)/2)

theorem align_unalign (v : Plane) : alignCentered (unalignCentered v)=v := by
  have h : √3≠0 := by positivity
  apply Prod.ext <;> dsimp [alignCentered,unalignCentered]
  · rw [← add_div, two_mul,add_halves,sub_add_add_cancel,add_halves]
  rw [← sub_div,add_sub_sub_cancel,add_self_div_two,mul_div_cancel₀ _ h]

theorem unalign_continuous : Continuous unalignCentered := by unfold unalignCentered; fun_prop

theorem unalign_nonzero {v : Plane} (h : v≠0) : unalignCentered v≠0 := by
  intro e; apply h
  rw [←align_unalign v,e]; apply Prod.ext <;> norm_num [alignCentered]

theorem ray_ne (v : directions) : v.val ≠ 0 := by
  intro e
  have h : v.val.1^2+v.val.2^2=1 := v.property
  simp [e] at h

open Tame.OneHole.Extraction.SideDiagram

theorem wedge_tests (v : directions) :
    let p := unalignCentered v.val
    (triangleGauge p < pentagonGauge p ↔ 1/2 < v.val.1) ∧
    (triangleGauge p = pentagonGauge p ↔ v.val.1 = -1 ∨ v.val.1 = 1/2) := by
  intro p
  let x := v.val.1
  let d := |p.2-p.1|
  have nn : 0 ≤ d := by unfold d; positivity
  have u : x^2 + 3*d^2 = 1 := by
    have a : x^2+v.val.2^2 = 1 := v.property
    have y : √3*(p.2-p.1) = v.val.2 := congrArg Prod.snd (align_unalign v.val)
    rw [← y,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at a
    unfold d
    rw [sq_abs,← a]
  have cmp : (x ≤ d ↔ x ≤ 1/2) ∧ (x < d ↔ x < 1/2) := by
    rcases le_or_gt 0 x with p|p
    · have hn : 0 ≤ (1:ℝ)/2 := by norm_num
      rw [←sq_le_sq₀ p nn,←sq_lt_sq₀ p nn,←sq_le_sq₀ p hn,←sq_lt_sq₀ p hn]
      constructor <;> constructor <;> intro h <;> linarith only [u,h]
    have l := p.trans_le nn
    have r := p.trans (show (0:ℝ)<1/2 from by norm_num)
    exact ⟨iff_of_true l.le r.le,iff_of_true l r⟩
  have z : d = 0 ↔ x = 1 ∨ x = -1 := by
    rw [← sq_eq_one_iff]
    constructor
    · intro e; simpa [e] using u
    intro e
    exact sq_eq_zero_iff.mp (by linarith only [e,u])
  have m : 2*(p.1+p.2) = x := congrArg Prod.fst (align_unalign v.val)
  obtain ⟨le,lt⟩ := gauge_cut (unalign_nonzero (ray_ne v))
  change pentagonGauge p ≤ triangleGauge p ↔ 2*(p.1+p.2) ≤ d at le
  change pentagonGauge p < triangleGauge p ↔ 2*(p.1+p.2) < d ∧ d ≠ 0 at lt
  rw [m,cmp.1] at le
  rw [m,cmp.2,ne_eq,z] at lt
  exact ⟨not_le.symm.trans ((not_congr le).trans not_le),by
    rw [eq_comm,eq_iff_le_not_lt,le,lt]
    change _ ↔ x = -1 ∨ x = 1/2
    constructor
    · rintro ⟨l,h⟩
      rcases l.eq_or_lt with e|e
      · exact .inr e
      exact .inl ((not_not.mp fun k => h ⟨e,k⟩).resolve_left
        (e.trans (half_lt_self zero_lt_one)).ne)
    rintro (h|h)
    · exact ⟨h.trans_le ((neg_nonpos.mpr zero_le_one).trans (half_pos zero_lt_one).le),
        fun m => m.2 (.inr h)⟩
    exact ⟨h.le,fun m => m.1.ne h⟩⟩

end
end Tame.Diagram.StandardMatch

end
