module

public import Intrexagon.CoverBoth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {a b d i j x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {B : ℝ → Set Event} {A : Bool → Set Strip} {s : Bool}

def bothTests (f : ℝ → Strip) (P Q : Set ℝ) : Set Flow.Times :=
  tests f P Q ∪ reversedTests f P Q

theorem pairedReview (tk : Pieces f I P Q) : Review f I (bothTests f P Q) := by
  refine ⟨tk.comp,tk.cont,tk.inj,union_subset tk.review.inside tk.reversed.inside,?_⟩
  rintro w (h|h)
  · exact tk.review.sameX _ h
  exact tk.reversed.sameX _ h

theorem bothFlip {i j : ℝ} (h : (i,j) ∈ bothTests f P Q) : (j,i) ∈ bothTests f P Q :=
  h.elim Or.inr Or.inl

def Obstacle (A : Bool → Set Strip) (B : ℝ → Set Event) (s : Bool) (z : Strip) :=
  blocked (A s) (B (weight s)) z

def Drives (A : Bool → Set Strip) (B : ℝ → Set Event) (u v : Strip) :=
  ∃ s : Bool, u ∈ A (!s) ∧ v ∈ A s ∧
    ¬ (Obstacle A B s u ∧ Obstacle A B (!s) v)

structure JointSweep (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (P Q : Set ℝ)
    (A : Bool → Set Strip) (δ : ℝ) : Prop where
  appr : PL.Made M
  short : Stack.Small M δ
  fixed : ∀ x, x ∈ A true → x ∈ A false → M x = x
  toward : ∀ s : Bool, ∀ x ∈ A (!s), 0 ≤ weight s * ((M x).2.2 - x.2.2)
  height : ∀ x, (M x).1 = x.1
  horiz : ∀ x, (M x).2.1 = x.2.1
  thin : ∀ L R, (∀ u, Thin f (Icc L R) u) → ∀ u, Thin (M ∘ f) (Icc L R) u
  old : ∀ i j, (i,j) ∈ bothTests f P Q → (M (f i)).2 = (M (f j)).2 →
    (f i).2.2 = (f j).2.2 ∧ ¬ Drives A (events f (bothTests f P Q)) (f i) (f j)

theorem jointSweep (pos : 0 < δ) (f : ℝ → Strip) (P Q : Set ℝ) (A : Bool → Set Strip) :
    ∃ M, JointSweep M f P Q A δ := by
  let G := Homeomorph.refl Strip
  have g : PL.Made G := (PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made
  let B := events f (bothTests f P Q)
  let z := stepY G δ (A true) (A false) (B 1) (B (-1))
  obtain ⟨a,m,th⟩ := choose_scale z f
  obtain ⟨M,ap,sm,e⟩ := scaled_slide g pos (A true) (A false) (B 1) (B (-1)) m
  have eq (x : Strip) : M x = scaled z a x := e x
  have strict (i j : ℝ) (h : (i,j) ∈ bothTests f P Q) (l : (f i).2.2 < (f j).2.2) :
      (M (f i)).2.2 < (M (f j)).2.2 := by
    rw [eq,eq]
    exact scaled_gap (E := B 1) (F := B (-1)) (A := A true) (B := A false) m l
      (.inr (rising_event h l)) (.inr (falling_event (bothFlip h) l)) G δ
  refine ⟨M,ap,sm,?_,?_,fun x => by rw [eq]; rfl,fun x => by rw [eq]; rfl,?_,?_⟩
  · intro x u v
    rw [eq]
    simp [Flow.scaled,slideY,z,stepY_zero u v]
  · intro s x h
    rw [eq]
    change 0 ≤ weight s * (x.2.2 + a * z x - x.2.2)
    rw [add_sub_cancel_left]
    cases s with
    | true =>
      change x ∈ A false at h
      rw [show weight true = 1 from rfl,one_mul]
      apply mul_nonneg m.1.le
      unfold z stepY
      rw [amplitude_zero h,sub_zero]
      exact div_nonneg (amplitude_nn _ _ _ _ _) (by norm_num)
    | false =>
      change x ∈ A true at h
      rw [show weight false = -1 from rfl,neg_one_mul,neg_nonneg]
      apply mul_nonpos_of_nonneg_of_nonpos m.1.le
      unfold z stepY
      rw [amplitude_zero h,zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (amplitude_nn _ _ _ _ _)) (by norm_num)
  · rw [funext eq]
    exact th
  intro i j h same
  have y := congrArg Prod.snd same
  have v : (f i).2.2 = (f j).2.2 := le_antisymm
    (le_of_not_gt fun l => (strict _ _ (bothFlip h) l).ne y.symm)
    (le_of_not_gt fun l => (strict _ _ h l).ne y)
  refine ⟨v,?_⟩
  rw [eq,eq] at same
  rintro ⟨s,u,w,n⟩
  cases s with
  | true => exact n (surviving (G := G) pos m v.ge u w same).2
  | false => exact n (surviving (G := G) pos m v.le w u same.symm).2.symm

end
end Tame.Level

end
