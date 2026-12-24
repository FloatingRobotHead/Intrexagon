module

public import Intrexagon.RetreatSpacing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode}

theorem bounded_squeeze {x y : ℕ → ℝ} {R : ℝ} (b : ∀ n, x n ≤ R)
    (l : ∀ n, x n ≤ y n) (r : ∀ n, y n ≤ x (n+1)) :
    ∃ a, Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 a) := by
  have h := monotone_nat_of_le_succ (fun n => (l n).trans (r n))
  have lim := tendsto_atTop_ciSup h ⟨R,by rintro _ ⟨i,rfl⟩; exact b i⟩
  exact ⟨_,lim,tendsto_of_tendsto_of_tendsto_of_le_of_le lim
    ((tendsto_add_atTop_iff_nat 1).mpr lim) l r⟩

theorem bounded_squeeze_rev {x y : ℕ → ℝ} {L : ℝ} (b : ∀ n, L ≤ x n)
    (l : ∀ n, y n ≤ x n) (r : ∀ n, x (n+1) ≤ y n) :
    ∃ a, Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 a) := by
  have h := antitone_nat_of_succ_le (fun n => (r n).trans (l n))
  have lim := tendsto_atTop_ciInf h ⟨L,by rintro _ ⟨i,rfl⟩; exact b i⟩
  exact ⟨_,lim,tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_add_atTop_iff_nat 1).mpr lim) lim r l⟩

namespace Run
variable (h : Run J K p m L R) (r : Target J K p L t R) (faith : Faithful J)

include r faith in
theorem clash (φ : ℕ → ℕ) {i j : ℝ}
    (bi : Tendsto (h.b ∘ φ) atTop (𝓝 i)) (ai : Tendsto (h.a ∘ φ) atTop (𝓝 i))
    (dj : Tendsto (h.d ∘ φ) atTop (𝓝 j)) (cj : Tendsto (h.c ∘ φ) atTop (𝓝 j)) :
    False := by
  obtain ⟨x,y,xy,bx,_,yd,_⟩ := h.internal r
  have li := ge_of_tendsto' bi (fun n => h.lb (φ n))
  have jr := le_of_tendsto' dj (fun n => h.dr (φ n))
  have ij := (le_of_tendsto' bi (fun n => bx (φ n))).trans_lt
    (xy.trans_le (ge_of_tendsto' dj (fun n => yd (φ n))))
  have fi := r.live i ⟨li,ij.le.trans jr⟩
  have fj := r.live j ⟨li.trans ij.le,jr⟩
  have bond := bond_limit faith fi fj ij (r.small li jr)
    ((bi.prodMk_nhds dj).frequently ((Eventually.of_forall fun n =>
      (h.B (φ n)).active.bond).frequently))
  have ac := le_of_tendsto_of_tendsto (fi.near tendsto_const_nhds ai).2.1
    (fj.near tendsto_const_nhds cj).2.1
    (Eventually.of_forall fun n => (h.F (φ n)).active.bond.lt.le)
  exact bond.lt.not_ge ac

include r faith in
theorem nested (φ : ℕ → ℕ)
    (first : ∀ n, h.b (φ (n+1)) ≤ h.a (φ n))
    (last : ∀ n, h.d (φ n) ≤ h.c (φ n))
    (more : ∀ n, h.c (φ n) ≤ h.d (φ (n+1))) : False := by
  obtain ⟨i,b,a⟩ := bounded_squeeze_rev (fun n => h.lb (φ n)) (fun n => (h.up (φ n)).first) first
  obtain ⟨j,d,c⟩ := bounded_squeeze (fun n => h.dr (φ n)) last more
  exact h.clash r faith φ b a d c

include r faith in
theorem turns (φ : ℕ → ℕ)
    (first : ∀ n, h.b (φ (n+1)) ≤ h.a (φ n))
    (last : ∀ n, h.c (φ n) ≤ h.d (φ n))
    (more : ∀ n, h.d (φ n) ≤ h.c (φ (n+1))) : False := by
  obtain ⟨i,b,a⟩ := bounded_squeeze_rev (fun n => h.lb (φ n)) (fun n => (h.up (φ n)).first) first
  obtain ⟨j,c,d⟩ := bounded_squeeze (fun n => h.cr (φ n)) last more
  exact h.clash r faith φ b a d c

include r faith in
theorem eventual (choice : LevelChoices J K p m) (no : ¬ Minor.HasCertificate K) :
    ∀ᶠ n in atTop, h.d n ≤ h.c n := by
  by_contra bad
  obtain ⟨s,φ,inc,a⟩ := h.subsequence bad
  apply h.turns r faith (fun n => φ (2*n))
  · intro n
    have x := inc (show 2*n < 2*n+1 by omega)
    have y := inc (show 2*n+1 < 2*(n+1) by omega)
    apply not_lt.mp
    intro gap
    exact h.strict (a (2*n+1)).1 y ((h.first x).trans (Or.inl gap.le))
  · exact fun n => (a _).1.le
  intro n
  exact h.spacing r choice no (inc (show 2*n < 2*n+1 by omega))
    (inc (show 2*n+1 < 2*(n+1) by omega)) (a _) (a _)

include h r faith in
theorem impossible (choice : LevelChoices J K p m) (rev : LevelChoices J K.back (-p) m)
    (no : ¬ Minor.HasCertificate K) : False := by
  have q := h.back.eventual r.back faith rev (fun u => no u.back)
  obtain ⟨N,w⟩ := eventually_atTop.mp ((h.eventual r faith choice no).and q)
  apply h.nested r faith (fun n => N+n)
  · intro n
    have e : backwards (h.a (N+n)) ≤ backwards (h.b (N+n+1)) :=
      (w _ (Nat.le_add_right N n)).2
    rw [← Nat.add_assoc]
    exact back_order.le_iff_ge.mp e
  · exact fun n => (w _ (Nat.le_add_right N n)).1
  intro n
  rw [← Nat.add_assoc]
  exact (h.down _).other.2

end Run
end
end Tame.Level

end
