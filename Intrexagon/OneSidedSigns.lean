module

public import Intrexagon.ClosedNonfull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def LeftMissing (J : Camera) (K : Knot) (p b k : ℝ) (s : Bool) (T Q : Set ℝ) :=
  ∀ i ∈ T, ∀ j ∈ Q, Bond J K p j i →
    ¬ Minus (orients s (level J K p k)) i ∧
      (¬ Plus (orients s (level J K p k)) j ∨
        (j = b ∧ ¬ Left (orients s (level J K p k)) b))

variable {a b p k i j : ℝ} {J : Camera} {K : Knot} {m : Mode} {T Q P : Set ℝ} {s : Bool}
  {g : ℝ → ℝ}

theorem MissingSign.at_left (v : MissingSign J K p k s T Q) :
    LeftMissing J K p b k s T Q := by
  intro i mi j mj f
  have a := not_or.mp (v _ mi _ mj f)
  exact ⟨a.2,Or.inl a.1⟩

theorem before_cut (no : ¬ Left g b) : ∀ᶠ i in 𝓝 b, i < b → g i ≤ 0 := by
  unfold Left at no
  push Not at no
  obtain ⟨a,ab,w⟩ := no
  filter_upwards [Ioi_mem_nhds ab] with i ai ib
  exact w i ⟨ai,ib⟩

theorem after_cut (no : ¬ Right g b) : ∀ᶠ i in 𝓝 b, b < i → g i ≤ 0 := by
  unfold Right at no
  push Not at no
  obtain ⟨a,ab,w⟩ := no
  filter_upwards [Iio_mem_nhds ab] with i ai ib
  exact w i ⟨ib,ai⟩

theorem LeftMissing.safe (h : LeftMissing J K p b k s T (closure Q))
    (op : ∀ j ∈ Q, j < b) (hi : ∀ i ∈ T, front J K p i)
    (hj : ∀ j ∈ closure Q, front J K p j) (mi : i ∈ T) :
    safeAgainst (Chord.image J K p) P Q i (weight s) := by
  intro j mj z same
  have f : Bond J K p j i := ⟨hj _ mj,hi _ mi,same.symm,z⟩
  obtain ⟨a,u⟩ := h i mi j mj f
  have ht : ∀ᶠ y in 𝓝 i, 0 ≤ orients s (level J K p k) y :=
    (not_frequently.mp a).mono fun _ e => not_lt.mp e
  have low : ∀ᶠ x in 𝓝 j, x ∈ Q → orients s (level J K p k) x ≤ 0 := by
    rcases u with l|⟨rfl,l⟩
    · exact (not_frequently.mp l).mono fun _ n _ => not_lt.mp n
    exact (before_cut l).mono fun _ n m => n (op _ m)
  filter_upwards [ht.prod_nhds low,oriented_bound f.high f.low k s] with w y r u
  exact (r y.1 (y.2 u.2.1)).1

end
end Tame.Level

end
