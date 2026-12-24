module

public import Intrexagon.FiniteFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b i j k x y z : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q : Set ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def Leans (f : ℝ → Strip) (k : ℝ) (P : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ᶠ x in 𝓝 i, x ∈ P → 0 ≤ weight s * ((f x).2.2 - k)

def Follows (f g : ℝ → Strip) (P : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ᶠ x in 𝓝 i, x ∈ P → 0 ≤ weight s * ((g x).2.2 - (f x).2.2)

theorem Leans.follows (a : Leans f k P i s) (z : Follows f g P i s) :
    Leans g k P i s := by
  filter_upwards [a,z] with x h n m
  linarith only [h m,n m]

theorem Retains.lean (q : Retains M k) (live : front J K p i)
    (z : ∀ᶠ x in 𝓝 i, x ∈ P → 0 ≤ orients s (level J K p k) x) :
    Leans (M ∘ Chord.image J K p) k P i s := by
  filter_upwards [z,near_ordinate (k := k) live] with x g h v
  have y := g v
  cases s with
  | true =>
    have a : k ≤ ordinate J K p x := not_lt.mp fun b => y.not_gt (h.2.mpr b)
    simp only [weight,↓reduceIte,one_mul,sub_nonneg]
    exact q.nonneg _ a
  | false =>
    simp [orients] at y
    have a : ordinate J K p x ≤ k := not_lt.mp fun b => y.not_gt (h.1.mpr b)
    simp only [weight,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_nonneg,sub_nonpos]
    exact q.nonpos _ a

theorem Retains.positive (q : Retains M k) (live : front J K p i)
    (z : ¬ Minus (orients s (level J K p k)) i) :
    Leans (M ∘ Chord.image J K p) k P i s :=
  q.lean live ((not_frequently.mp z).mono fun _ n _ => not_lt.mp n)

theorem Retains.negative (q : Retains M k) (live : front J K p i)
    (z : ¬ Facing (orients s (level J K p k)) P i) :
    Leans (M ∘ Chord.image J K p) k P i (!s) := by
  apply q.lean live
  rw [orients_not]
  filter_upwards [not_frequently.mp z] with x n m
  exact neg_nonneg.mpr (not_lt.mp fun w => n ⟨m,w⟩)

theorem Leans.pair (a : Leans f k P i s) (b : Leans f k Q j (!s)) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), w.1 ∈ P → w.2 ∈ Q →
      weight s * ((f w.2).2.2 - (f w.1).2.2) ≤ 0 ∧
      ((f w.1).2.2 = (f w.2).2.2 → (f w.1).2.2 = k) := by
  filter_upwards [a.prod_nhds b] with w u m n
  have y := u.1 m
  have z := u.2 n
  cases s <;> simp [weight] at y z ⊢ <;> constructor <;> intros <;> linarith

end
end Tame.Level

end
