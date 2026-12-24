module

public import Intrexagon.BarrierMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

def Cone (A B : Set Z) (m : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, i.2 - j.2 ≤ m * |i.1 - j.1|

def Slope (g : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ x y, g x - g y ≤ M * |x-y|

structure Tight (A B : Set Z) (M : ℝ) (g : ℝ → ℝ) : Prop where
  pos : 0 ≤ M
  bound : Slope g M
  lower : ∀ i ∈ A, i.2 ≤ g i.1
  upper : ∀ j ∈ B, g j.1 ≤ j.2
  equal : ∀ x, g x.1 = x.2 → (x ∈ A ↔ x ∈ B)

variable {A B : Set Z} {m M : ℝ} {g : ℝ → ℝ} {i j : Z} {x y : ℝ}

theorem Slope.cont (h : Slope g M) (p : 0 ≤ M) : Continuous g := by
  suffices LipschitzWith ⟨M,p⟩ g from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,abs_sub_le_iff]
  exact ⟨h _ _,by rw [abs_sub_comm x y]; exact h y x⟩

def base (M x : ℝ) (z : Z) : ℝ := z.2 - M * |x-z.1|
def roof (M x : ℝ) (z : Z) : ℝ := z.2 + M * |x-z.1|

theorem Cone.gap (h : Cone A B m) (p : 0 ≤ m) (l : m < M) (a : i ∈ A) (b : j ∈ B)
    (x : ℝ) : base M x i ≤ roof M x j ∧ (base M x i = roof M x j → i = j ∧ i.1 = x) := by
  have k : i.2 - j.2 ≤ m * (|x-i.1| + |x-j.1|) :=
    (h i a j b).trans (mul_le_mul_of_nonneg_left (by
      rw [abs_sub_comm x i.1]; exact abs_sub_le _ _ _) p)
  have z : 0 ≤ |x-i.1| + |x-j.1| := by positivity
  unfold base roof
  constructor
  · linarith only [k,mul_le_mul_of_nonneg_right l.le z]
  intro e
  have s : |x-i.1| + |x-j.1| = 0 :=
    le_antisymm (le_of_not_gt fun a => by
      linarith only [e,k,mul_lt_mul_of_pos_right l a]) z
  obtain ⟨u,v⟩ := add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _) |>.mp s
  have ei := sub_eq_zero.mp (abs_eq_zero.mp u)
  have ej := sub_eq_zero.mp (abs_eq_zero.mp v)
  rw [u,v,mul_zero,sub_zero,add_zero] at e
  exact ⟨Prod.ext (ei.symm.trans ej) e,ei.symm⟩

theorem base_bound (p : 0 ≤ M) (i : Z) (x y : ℝ) :
    base M x i - base M y i ≤ M * |x-y| := by
  have l := abs_sub_le y x i.1
  rw [abs_sub_comm y x] at l
  unfold base
  linarith only [mul_le_mul_of_nonneg_left l p]

theorem roof_bound (p : 0 ≤ M) (j : Z) (x y : ℝ) :
    roof M x j - roof M y j ≤ M * |x-y| := by
  unfold roof
  linarith only [mul_le_mul_of_nonneg_left (abs_sub_le x y j.1) p]

theorem Cone.tight (h : Cone A B m) (p : 0 ≤ m) (l : m < M)
    (ca : IsCompact A) (cb : IsCompact B) (na : A.Nonempty) (nb : B.Nonempty) :
    ∃ g, Tight A B M g := by
  have pm := p.trans l.le
  choose P a u using fun x => ca.exists_isMaxOn na (f := base M x)
    (by unfold base; fun_prop)
  choose Q b v using fun x => cb.exists_isMinOn nb (f := roof M x)
    (by unfold roof; fun_prop)
  let f (x) := base M x (P x)
  let r (x) := roof M x (Q x)
  let g (x) := (f x + r x) / 2
  have fj (x y) : f x - f y ≤ M * |x-y| :=
    (sub_le_sub_left (show base M y (P x) ≤ f y from u y (a x)) (f x)).trans
      (base_bound pm _ _ _)
  have rj (x y) : r x - r y ≤ M * |x-y| :=
    (sub_le_sub (show r x ≤ roof M x (Q y) from v x (b y)) le_rfl : r x - r y ≤ roof M x (Q y) - r y).trans
      (roof_bound pm _ _ _)
  have fg (x) : f x ≤ g x ∧ g x ≤ r x := by
    have t : f x ≤ r x := (h.gap p l (a x) (b x) x).1
    dsimp only [g]
    constructor <;> linarith only [t]
  have bot (i) (m : i ∈ A) : i.2 ≤ f i.1 := by
    have w : base M i.1 i ≤ f i.1 := u _ m
    simpa only [base,sub_self,abs_zero,mul_zero,sub_zero] using w
  have top (j) (m : j ∈ B) : r j.1 ≤ j.2 := by
    have w : r j.1 ≤ roof M j.1 j := v _ m
    simpa only [roof,sub_self,abs_zero,mul_zero,add_zero] using w
  refine ⟨g,pm,?_,fun i m => (bot i m).trans (fg _).1,
    fun j m => (fg _).2.trans (top j m),?_⟩
  · intro x y
    dsimp only [g]
    linarith only [fj x y,rj x y]
  intro z e
  dsimp only [g] at e
  constructor
  · intro m
    have t : base M z.1 z = roof M z.1 (Q z.1) := by
      change base M z.1 z = r z.1
      simp only [base,sub_self,abs_zero,mul_zero,sub_zero]
      linarith only [e,bot _ m,show f z.1 ≤ r z.1 from (fg _).1.trans (fg _).2]
    rw [((h.gap p l m (b _) _).2 t).1]
    exact b _
  intro m
  have t : base M z.1 (P z.1) = roof M z.1 z := by
    change f z.1 = roof M z.1 z
    simp only [roof,sub_self,abs_zero,mul_zero,add_zero]
    linarith only [e,top _ m,show f z.1 ≤ r z.1 from (fg _).1.trans (fg _).2]
  rw [← ((h.gap p l (a _) m _).2 t).1]
  exact a _

end
end Tame.Engulf

end
