module

public import Intrexagon.BrownQuotient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev UnitShell (V : Type) [NormedAddCommGroup V] := ↥(sphere (0:V) 1)

omit [NormedSpace ℝ V] in
theorem unit (x : UnitShell V) : ‖x.val‖ = 1 := by simp

def gap (s : ℝ) := min (1/2) (2*(1-s))

theorem gap_pos {s : ℝ} (l : s < 1) : 0 < gap s :=
  lt_min (half_pos zero_lt_one) (mul_pos zero_lt_two (sub_pos.mpr l))

theorem gap_cont : Continuous gap :=
  continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))

def radius (s : ℝ) := s / gap s

theorem radius_linear {s : ℝ} (h : 1/2 ≤ 2*(1-s)) : radius s = 2*s := by
  rw [radius,gap,min_eq_left h, div_div_eq_mul_div,div_one,mul_comm]

def polar (p : UnitShell V × I) : OnePoint V :=
  if p.2.val = 1 then ∞ else ↑(radius p.2.val • p.1.val)

theorem polar_val {p : UnitShell V × I} (l : p.2.val < 1) :
    polar p = ↑(radius p.2.val • p.1.val) := ite_eq_right l.ne

theorem radius_norm (x : UnitShell V) {s : ℝ} (u : 0 ≤ s) (l : s < 1) :
    ‖radius s • x.val‖ = radius s := by
  rw [norm_smul,unit,mul_one,radius,Real.norm_of_nonneg (div_nonneg u (gap_pos l).le)]

theorem polar_right [FiniteDimensional ℝ V] {p : UnitShell V × I} (u : 0 < p.2.val) :
    polar p = swap 0 (↑((gap p.2.val/p.2.val) • p.1.val) : OnePoint V) := by
  rcases p.2.property.2.eq_or_lt with l|l
  · rw [polar,ite_eq_left l,l,show gap 1 = 0 by simp [gap],zero_div,zero_smul,swap_self]
  have k := gap_pos l
  let q := gap p.2.val/p.2.val
  have pq : 0 < q := div_pos k u
  have n : dist (q • p.1.val) 0 = q := by
    rw [dist_zero_right,norm_smul,unit,mul_one,Real.norm_of_nonneg pq.le]
  have z : q • p.1.val ≠ (0:V) := dist_pos.mp (n.symm ▸ pq)
  rw [polar_val l,swap_of_ne z,invAt,n,sub_zero,add_zero,smul_smul]
  have v : q⁻¹ ^ 2 * q = radius p.2.val := by
    rw [sq,mul_assoc,inv_mul_cancel₀ pq.ne',mul_one]
    exact inv_div _ _
  rw [v]

theorem polar_cont [FiniteDimensional ℝ V] : Continuous (polar (V := V)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have x : Continuous (fun p : UnitShell V × I => p.1.val) := continuous_fst.subtype_val
  have s : Continuous (fun p : UnitShell V × I => p.2.val) := continuous_snd.subtype_val
  rcases p.2.property.2.eq_or_lt with l|l
  · have u : 0 < p.2.val := l.symm ▸ zero_lt_one
    have c : ContinuousAt (fun y : UnitShell V × I => gap y.2.val/y.2.val) p :=
      (gap_cont.comp s).continuousAt.div s.continuousAt u.ne'
    apply (((involution (0:V)).continuous.comp OnePoint.continuous_coe).continuousAt.comp
      (c.smul x.continuousAt)).congr
    exact ((s.tendsto p).eventually (lt_mem_nhds u)).mono fun y h => (polar_right h).symm
  have c : ContinuousAt (fun z : UnitShell V × I => radius z.2.val) p :=
    s.continuousAt.div (gap_cont.comp s).continuousAt (gap_pos l).ne'
  apply (OnePoint.continuous_coe.continuousAt.comp (c.smul x.continuousAt)).congr
  exact ((s.tendsto p).eventually (gt_mem_nhds l)).mono fun y h => (polar_val h).symm

theorem polar_inj : InjOn (polar (V := V)) (middle (UnitShell V)) := by
  intro x u y v e
  rw [polar_val u.2,polar_val v.2,OnePoint.coe_eq_coe] at e
  have a := congrArg norm e
  rw [radius_norm _ u.1.le u.2,radius_norm _ v.1.le v.2] at a
  have sm : StrictMonoOn radius (Ioo (0:ℝ) 1) := fun _ i _ j k =>
    div_lt_div₀ k (min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left k.le _) zero_le_two)) j.1.le (gap_pos j.2)
  have s : x.2.val = y.2.val := sm.injOn u v a
  rw [s] at e
  have m : 0 < radius y.2.val := div_pos v.1 (gap_pos v.2)
  have i := congrArg (fun z => (radius y.2.val)⁻¹ • z) e
  exact Prod.ext (Subtype.ext (by simpa only [inv_smul_smul₀ m.ne'] using i)) (Subtype.ext s)

theorem polar_suspension [FiniteDimensional ℝ V] [Nonempty (UnitShell V)] :
    Suspension (polar (V := V)) ↑(0:V) ∞ := by
  have z (x : UnitShell V) : polar (x,0) = ↑(0:V) := by
    rw [polar_val (show ((x,(0:I)).2.val) < 1 from zero_lt_one)]
    simp [radius]
  have w (x : UnitShell V) : polar (x,1) = ∞ := ite_eq_left rfl
  refine ⟨polar_cont,?_,polar_inj,z,w⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty (UnitShell V))
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨(a,1),w a⟩
  | coe y =>
    rcases eq_or_ne y 0 with e|e
    · subst y; exact ⟨(a,0),z a⟩
    have p := norm_pos_iff.mpr e
    have c : Continuous (fun s => s - ‖y‖ * gap s) :=
      continuous_id.sub (continuous_const.mul gap_cont)
    obtain ⟨s,⟨a,b⟩,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn
      (show (0:ℝ) ∈ Icc (0 - ‖y‖ * gap 0) (1 - ‖y‖ * gap 1) from
        ⟨sub_le_self _ (mul_nonneg p.le (gap_pos zero_lt_one).le),by simp [gap]⟩)
    have h := sub_eq_zero.mp e
    have l := b.lt_of_ne (by intro w; rw [w] at h; simp [gap] at h)
    let r : I := ⟨s,a,b⟩
    have t : radius r.val = ‖y‖ := (div_eq_iff (gap_pos l).ne').mpr h
    have m : ‖y‖⁻¹ • y ∈ sphere (0:V) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
    refine ⟨(⟨_,m⟩,r),?_⟩
    rw [polar_val (p := (⟨_,m⟩,r)) l]
    change (↑(radius r.val • ‖y‖⁻¹ • y) : OnePoint V) = ↑y
    rw [t,smul_inv_smul₀ p.ne']

end
end Tame.Brown

end
