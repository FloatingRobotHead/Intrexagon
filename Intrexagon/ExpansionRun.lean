module

public import Intrexagon.RetreatTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure Run (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L R : ℝ) where
  b : ℕ → ℝ
  d : ℕ → ℝ
  a : ℕ → ℝ
  c : ℕ → ℝ
  B : ∀ n, BPair J K p m (b n) (d n)
  F : ∀ n, FPair J K p m (a n) (c n)
  lb : ∀ n, L ≤ b n
  dr : ∀ n, d n ≤ R
  la : ∀ n, L ≤ a n
  cr : ∀ n, c n ≤ R
  up : ∀ n, Outward J K p m (b n) (d n) (a n) (c n)
  down : ∀ n, Outward J K.back (-p) m (backwards (c n)) (backwards (a n))
    (backwards (d (n+1))) (backwards (b (n+1)))

variable {J : Camera} {K : Knot} {p L t R i j : ℝ} {m : Mode}

theorem Earlier.eq (a : Earlier J K p m i j) (b : Earlier J K p m j i) :
    ordinate J K p i = ordinate J K p j := by
  rcases le_total i j with e|e
  · exact BlockLE.link b e
  exact (BlockLE.link a e).symm

namespace Run
variable (h : Run J K p m L R) {n k l : ℕ}

def back : Run J K.back (-p) m (backwards R) (backwards L) where
  b n := backwards (h.c n)
  d n := backwards (h.a n)
  a n := backwards (h.d (n+1))
  c n := backwards (h.b (n+1))
  B n := h.F n
  F n := (h.B (n+1)).reverse
  lb n := sub_le_sub_left (h.cr n) _
  dr n := sub_le_sub_left (h.la n) _
  la n := sub_le_sub_left (h.dr (n+1)) _
  cr n := sub_le_sub_left (h.lb (n+1)) _
  up := h.down
  down n := by
    simpa only [back_twice,neg_neg,back_back] using h.up (n+1)

theorem left (nk : n ≤ k) : Earlier J K p m (h.b k) (h.b n) := by
  induction k, nk using Nat.le_induction with
  | base => exact Or.inl le_rfl
  | succ k _ ih => exact ((h.down k).other.1.trans (Or.inl (h.up k).first)).trans ih

theorem right (nk : n ≤ k) : Earlier J K p m (h.d n) (h.d k) := by
  induction k, nk using Nat.le_induction with
  | base => exact Or.inl le_rfl
  | succ k _ ih => exact (ih.trans (h.up k).more).trans (Or.inl (h.down k).other.2)

theorem first (nk : n < k) : Earlier J K p m (h.b k) (h.a n) :=
  (h.left (show n+1 ≤ k from nk)).trans (h.down n).other.1

theorem last (nk : n ≤ k) : Earlier J K p m (h.d n) (h.c k) :=
  (h.right nk).trans (h.up k).more

theorem internal (r : Target J K p L t R) :
    ∃ x y, x < y ∧ (∀ n, h.b n ≤ x) ∧ (∀ n, h.a n ≤ x) ∧
      (∀ n, y ≤ h.d n) ∧ (∀ n, y ≤ h.c n) := by
  obtain ⟨x,y,xy,u,v⟩ := (h.B 0).separate
    (fun _ e => r.live _ (Icc_subset_Icc (h.lb 0) (h.dr 0) e))
  exact ⟨x,y,xy,fun n => u _ (h.left (Nat.zero_le n)),
    fun n => (h.up n).first.trans (u _ (h.left (Nat.zero_le n))),
    fun n => v _ (h.right (Nat.zero_le n)),fun n => v _ (h.last (Nat.zero_le n))⟩

def inward (s : Bool) (n : ℕ) :=
  h.c n < h.d n ∧ TurnsIn J K p s (h.b n) (h.d n)

theorem retreat (x : h.c n < h.d n) : Retreat J K p m (h.b n) (h.d n) (h.a n) (h.c n) :=
  (h.up n).last.resolve_left x.not_ge

theorem strict (x : h.c n < h.d n) (nk : n < k) : ¬ Earlier J K p m (h.b n) (h.b k) :=
  fun e => (h.retreat x).strict (e.trans (h.first nk))

theorem recede (x : h.c n < h.d n) (nk : n < k) : h.b k < h.b n :=
  not_le.mp (fun e => h.strict x nk (Or.inl e))

theorem squeeze (nk : n ≤ k) (kl : k ≤ l) (z : h.c l ≤ h.d n) :
    ordinate J K p (h.b k) = ordinate J K p (h.b n) := by
  rw [← (h.B k).active.bond.on,← (h.B n).active.bond.on]
  exact ((h.last kl).trans (Or.inl z)).eq (h.right nk)

end Run
end
end Tame.Level

end
