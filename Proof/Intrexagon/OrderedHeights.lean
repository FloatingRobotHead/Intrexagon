module

public import Intrexagon.Made
public import Intrexagon.Height

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Vertical.Data
open Set Function Topology Filter
noncomputable section
variable {T V : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : T → V} {z h : T → ℝ}

def Matches (f : T → V) (z h : T → ℝ) (p : ℝ × V) (b : ℝ) : Prop :=
  Real.exp (b-p.1) * cost f z h p.2 p.1 b = cost f h z p.2 b p.1

private theorem match_points (d : Data f z h) :
    ∃ F : ℝ × V → ℝ, Continuous F ∧ ∀ p b, Matches f z h p b ↔ b = F p := by
  obtain ⟨r,c,e⟩ := (d.prices Prod.snd (ContinuousLinearMap.fst ℝ ℝ V) continuous_snd).solve
  refine ⟨fun p => p.1 + r p,continuous_fst.add c,fun p b => ?_⟩
  have u : Matches f z h p b ↔ b - p.1 = r p := by
    simpa only [Matches,Balance,show (ContinuousLinearMap.fst ℝ ℝ V) p = p.1 from rfl,
      show p.1 + (b-p.1) = b by ring]
      using e p (b-p.1)
  rw [u,sub_eq_iff_eq_add,add_comm]

omit [NormedSpace ℝ V] [TopologicalSpace T] [CompactSpace T] [Nonempty T] in
private theorem flipped {p : ℝ × V} {b : ℝ} (w : Matches f z h p b) :
    Matches f h z (b,p.2) p.1 := by
  change Real.exp (p.1-b) * cost f h z p.2 b p.1 = cost f z h p.2 p.1 b
  rw [← neg_sub b,Real.exp_neg,← show _ = cost f h z p.2 b p.1 from w]
  exact inv_mul_cancel_left₀ (Real.exp_pos _).ne' _

omit [NormedSpace ℝ V] in
private theorem ordered (d : Data f z h) {u : V} {a b x y : ℝ}
    (A : Matches f z h (a,u) x) (B : Matches f z h (b,u) y) (lt : a < b) :
    x ≤ y := by
  by_contra! bad
  change Real.exp (x-a) * cost f z h u a x = cost f h z u x a at A
  change Real.exp (y-b) * cost f z h u b y = cost f h z u y b at B
  have left : cost f z h u b y ≤ cost f z h u a x :=
    (d.increasing u b bad.le).trans (d.decreasing u x lt.le)
  have right : cost f h z u x a ≤ cost f h z u y b :=
    (d.swap.increasing u x lt.le).trans (d.swap.decreasing u b bad.le)
  have zero : cost f z h u a x = 0 := by
    by_contra nz
    have pos := lt_of_le_of_ne (d.nonneg u a x) (Ne.symm nz)
    have small := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
      (show y-b < x-a by linarith)) pos
    rw [← A,← B] at right
    exact small.not_ge (right.trans (mul_le_mul_of_nonneg_left left (Real.exp_pos _).le))
  rw [zero,mul_zero] at A
  have nz := le_antisymm (left.trans_eq zero) (d.nonneg u b y)
  rw [nz,mul_zero] at B
  obtain ⟨i,iu,ia,xi⟩ := d.cost_zero.mp zero
  obtain ⟨j,ju,jy,bj⟩ := d.swap.cost_zero.mp B.symm
  have e := (d.order i j (iu.trans ju.symm)).mp (ia.trans (lt.le.trans bj))
  exact bad.not_ge (xi.trans (e.trans jy))

theorem rising (d : Data f z h) :
    ∃ H : (ℝ × V) ≃ₜ (ℝ × V), PL.Rising H ∧ ∀ i, H (z i,f i) = (h i,f i) := by
  obtain ⟨F,cF,w⟩ := d.match_points
  obtain ⟨G,cG,v⟩ := d.swap.match_points
  let R (p : ℝ × V) := (F p,p.2)
  let S (p : ℝ × V) := (G p,p.2)
  have left : LeftInverse S R := fun x =>
    Prod.ext ((v _ _).mp (flipped ((w x _).mpr rfl))).symm rfl
  have right : RightInverse S R := fun x =>
    Prod.ext ((w _ _).mp (flipped ((v x _).mpr rfl))).symm rfl
  let H : (ℝ × V) ≃ₜ (ℝ × V) :=
    ⟨⟨R,S,left,right⟩,cF.prodMk continuous_snd,cG.prodMk continuous_snd⟩
  refine ⟨H,⟨fun _ => rfl,?_⟩,?_⟩
  · rintro ⟨a,u⟩ ⟨b,v'⟩ (eq : u = v') (lt : a < b)
    subst v'
    have le := d.ordered ((w (a,u) _).mpr rfl) ((w (b,u) _).mpr rfl) lt
    exact le.lt_of_ne fun e => lt.ne (congrArg Prod.fst (H.injective
      (show H (a,u) = H (b,u) from Prod.ext e rfl)))
  intro i
  refine Prod.ext ((w _ _).mp ?_).symm rfl
  change Real.exp (h i-z i) * cost f z h (f i) (z i) (h i) = cost f h z (f i) (h i) (z i)
  rw [d.cost_zero.mpr ⟨i,rfl,le_rfl,le_rfl⟩,
    d.swap.cost_zero.mpr ⟨i,rfl,le_rfl,le_rfl⟩,mul_zero]

theorem approximate [ProperSpace V] (d : Data f z h) :
    ∃ H : (ℝ × V) ≃ₜ (ℝ × V), PL.Made H ∧ PL.Rising H ∧
      ∀ i, H (z i,f i) = (h i,f i) := by
  obtain ⟨H,u,v⟩ := d.rising
  exact ⟨H,u.made,u,v⟩

end
end Tame.Vertical.Data

end
