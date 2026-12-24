module

public import Intrexagon.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turn
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section
open scoped Classical

variable {p q y : Strip}

theorem lift_unique {a b : ℝ} (h : modOne a = modOne b) :
    ∃ m : ℤ, b = a + m := by
  have eq : modOne (b-a) = 0 := by
    rw [← add_left_inj (modOne a),← modOne_add,sub_add_cancel,h,zero_add]
  obtain ⟨m,em⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp eq
  simp only [zsmul_eq_mul,mul_one] at em
  exact ⟨m,(sub_eq_iff_eq_add'.mp em.symm)⟩

def hit (p y : Strip) : ℤ := if modOne p.1 = modOne y.1 then 1 else 0

theorem pitch_right (p y : Strip) :
    ∀ᶠ v in fromRight y, pitch p v = pitch p y := by
  apply tendsto_pure.mp
  apply (tendsto_floor_right_pure_floor (y.1-p.1)).comp
    (f := fun v : Strip => v.1-p.1)
  exact ContinuousAt.continuousWithinAt ((continuous_fst.sub continuous_const).continuousAt)
    |>.tendsto_nhdsWithin (fun v h => sub_le_sub_right (show y.1 ≤ v.1 from h) p.1)

theorem pitch_left (p y : Strip) :
    ∀ᶠ v in fromLeft y, pitch p v = pitch p y - hit p y := by
  have h : pitch p y - hit p y = ⌈y.1-p.1⌉ - 1 := by
    unfold pitch hit
    split
    next e =>
      obtain ⟨m,eq⟩ := lift_unique e
      rw [eq,add_sub_cancel_left,Int.floor_intCast,Int.ceil_intCast]
    next n =>
      rw [sub_zero]
      have ne : ⌊y.1-p.1⌋ ≠ ⌈y.1-p.1⌉ := by
        intro e
        have eq := le_antisymm (Int.floor_le _) (e.symm ▸ Int.le_ceil (y.1-p.1))
        exact n (by rw [sub_eq_iff_eq_add'.mp eq.symm,modOne_add,modOne_integer,add_zero])
      exact eq_sub_of_add_eq (le_antisymm ((Int.floor_le_ceil _).lt_of_ne ne)
        (Int.ceil_le_floor_add_one _))
  rw [h]
  apply tendsto_pure.mp
  apply (tendsto_floor_left_pure_ceil_sub_one (y.1-p.1)).comp
    (f := fun v : Strip => v.1-p.1)
  exact ContinuousAt.continuousWithinAt ((continuous_fst.sub continuous_const).continuousAt)
    |>.tendsto_nhdsWithin (fun v h => sub_lt_sub_right (show v.1 < y.1 from h) p.1)

def sweeps (p q y : Strip) : Prop :=
  ∃ u ∈ Icc (0:ℝ) 1, modOne (p.1 + u * (q.1-p.1)) = modOne y.1

theorem sweeps.start (h : modOne p.1 = modOne y.1) : sweeps p q y :=
  ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using h⟩

theorem sweeps.finish (h : modOne q.1 = modOne y.1) : sweeps p q y :=
  ⟨1,⟨zero_le_one,le_rfl⟩,by simpa using h⟩

theorem sweeps.of_ne (h : pitch p y ≠ pitch q y) : sweeps p q y := by
  let f (u : ℝ) := y.1 - (p.1 + u * (q.1-p.1))
  have zero : f 0 = y.1-p.1 := by simp [f]
  have one : f 1 = y.1-q.1 := by simp [f]
  have step {a b : ℝ} (l : ⌊a⌋ < ⌊b⌋) : (⌊b⌋:ℝ) ∈ uIcc a b :=
    mem_uIcc_of_le (Int.floor_lt.mp l).le (Int.floor_le _)
  have mid : ∃ n : ℤ, (n:ℝ) ∈ uIcc (f 0) (f 1) := by
    rw [zero,one]
    rcases h.lt_or_gt with l|l
    · exact ⟨_, step l⟩
    rw [uIcc_comm]
    exact ⟨_, step l⟩
  obtain ⟨n,hn⟩ := mid
  obtain ⟨u,hu,e⟩ := intermediate_value_uIcc (a:=0) (b:=1) (show Continuous f by
    unfold f; fun_prop).continuousOn hn
  rw [uIcc_of_le zero_le_one] at hu
  refine ⟨u,hu,?_⟩
  unfold f at e
  exact (show modOne _ = modOne y.1 by
    rw [sub_eq_iff_eq_add'.mp e,modOne_add _ (n:ℝ),modOne_integer,add_zero])

def phase (p q y : Strip) : ℝ :=
  (AddCircle.equivIco (1:ℝ) (-(1/2)) (modOne y.1 - modOne p.1)).val / (q.1-p.1)

theorem phase_local (short : |q.1-p.1| < 1/2) (sep : q.1 ≠ p.1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (e : modOne (p.1 + u * (q.1-p.1)) = modOne y.1) :
    phase p q y = u ∧ ContinuousAt (phase p q) y := by
  have h : |u * (q.1-p.1)| < 1/2 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt short
  have m : u * (q.1-p.1) ∈ Ioo (-(1/2):ℝ) (-(1/2)+1) := by
    rw [neg_add_eq_sub,sub_half]
    exact abs_lt.mp h
  have f : modOne y.1 - modOne p.1 = modOne (u*(q.1-p.1)) := by
    rw [← e,modOne_add,add_sub_cancel_left]
  constructor
  · rw [phase,f,modOne,AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self m)]
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr sep)
  have n : modOne y.1 - modOne p.1 ≠ modOne (-(1/2)) := by
    rw [f]
    exact fun w => m.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ))
      (Ioo_subset_Ico_self m) (left_mem_Ico.mpr (lt_add_of_pos_right _ zero_lt_one))).mp w)
  have c : Continuous (fun v : Strip => modOne v.1 - modOne p.1) :=
    (modOne_cont.comp continuous_fst).sub continuous_const
  have z := (AddCircle.continuousAt_equivIco _ _ n).comp (f := fun v : Strip =>
    modOne v.1 - modOne p.1) (c.continuousAt (x := y))
  exact (continuous_subtype_val.continuousAt.comp z).div_const _

end
end Tame.Turn

end
