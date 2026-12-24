module

public import Intrexagon.JointChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {u v : Z}
variable {s : Bool} {E : Set Flow.Times} {A : Set Strip}

def Facing (g : ℝ → ℝ) (P : Set ℝ) (i : ℝ) :=
  ∃ᶠ x in 𝓝 i, x ∈ P ∧ 0 < g x

def HighSafe (J : Camera) (K : Knot) (p k : ℝ) (Q : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ j ∈ closure Q, Bond J K p j i →
    ¬ Minus (orients s (level J K p k)) i ∧ ¬ Facing (orients s (level J K p k)) Q j

def LowSafe (J : Camera) (K : Knot) (p k : ℝ) (P : Set ℝ) (j : ℝ) (s : Bool) :=
  ∀ i ∈ closure P, Bond J K p j i →
    ¬ Plus (orients s (level J K p k)) j ∧ ¬ Facing (orients (!s) (level J K p k)) P i

theorem Facing.plus {g : ℝ → ℝ} (h : Facing g P i) : Plus g i :=
  h.mono fun _ a => a.2

theorem germ_at_rank (hi : front J K p i) (e : ordinate J K p i = k)
    (sep : i ∉ closure Q)
    (rel : ∀ j, (i,j) ∈ closure E → proj J K p i = proj J K p j →
      front J K p j ∧ ¬ Minus (orients s (level J K p k)) i ∧
        ¬ Facing (orients s (level J K p k)) Q j)
    (incl : ∀ w ∈ E, w.1 ∈ Q ∨ w.2 ∈ Q) :
    GermSign (Chord.image J K p) E i s := by
  intro j h y
  obtain ⟨hj,n,b⟩ := rel j h y
  have a : ∀ᶠ u in 𝓝 i, u ∉ Q ∧ 0 ≤ orients s (level J K p k) u :=
    (not_frequently.mp (mt mem_closure_iff_frequently.mpr sep)).and
      ((not_frequently.mp n).mono fun _ m => not_lt.mp m)
  have c : ∀ᶠ u in 𝓝 j, u ∈ Q → orients s (level J K p k) u ≤ 0 :=
    (not_frequently.mp b).mono fun _ m v => not_lt.mp fun z => m ⟨v,z⟩
  filter_upwards [a.prod_nhds c,oriented_bound hi hj k s] with w t r z
  have u := r t.1.2 (t.2 ((incl _ z).resolve_left t.1.1))
  exact ⟨u.1,fun eq => (u.2 eq).trans e.symm⟩

theorem TwoRanks.limit (v : TwoRanks J K p I P Q)
    (h : (i,j) ∈ closure (tests (Chord.image J K p) P Q)) (neq : i ≠ j)
    (eq : proj J K p i = proj J K p j) :
    i ∈ closure P ∧ j ∈ closure Q ∧ Bond J K p j i := by
  obtain ⟨a,b,z⟩ := v.tk.test_limit h
  have u := v.tk.review.bounds h
  exact ⟨a,b,v.live _ u.2,v.live _ u.1,eq.symm,z.lt_of_ne
    (fun e => neq (v.tk.inj u.1 u.2 (Prod.ext e.symm eq)))⟩

theorem flip_limit (h : (i,j) ∈ closure (reversedTests f P Q)) :
    (j,i) ∈ closure (tests f P Q) :=
  (MapsTo.closure (f := Prod.swap) (s := reversedTests f P Q) (t := tests f P Q)
    (fun _ a => a) continuous_swap) h

theorem HighSafe.germ (h : HighSafe J K p k Q i s) (v : TwoRanks J K p I P Q)
    (mi : i ∈ P) (e : ordinate J K p i = k) :
    GermSign (Chord.image J K p) (bothTests (Chord.image J K p) P Q) i s := by
  have sep := v.apart _ mi
  refine germ_at_rank (v.live _ (v.tk.first mi)) e sep ?_ ?_
  · intro j m y
    rw [bothTests,closure_union] at m
    rcases m with a|a
    · have mj := (v.tk.test_limit a).2.1
      have b := (v.limit a (fun z => sep (z.symm ▸ mj)) y).2.2
      exact ⟨b.low,h _ mj b⟩
    exact (sep (v.tk.test_limit (flip_limit a)).2.1).elim
  rintro w (a|a)
  · exact Or.inr a.2.1
  exact Or.inl a.2.1

theorem LowSafe.germ (h : LowSafe J K p k P j s) (v : TwoRanks J K p I P Q)
    (mj : j ∈ Q) (e : ordinate J K p j = k) :
    GermSign (Chord.image J K p) (bothTests (Chord.image J K p) P Q) j (!s) := by
  have sep := v.back _ mj
  refine germ_at_rank (v.live _ (v.tk.last mj)) e sep ?_ ?_
  · intro i m y
    rw [bothTests,closure_union] at m
    rcases m with a|a
    · exact (sep (v.tk.test_limit a).1).elim
    have mi := (v.tk.test_limit (flip_limit a)).1
    have b := (v.limit (flip_limit a) (fun z => sep (z ▸ mi)) y.symm).2.2
    obtain ⟨n,w⟩ := h _ mi b
    exact ⟨b.high,by rwa [orients_not,minus_neg],w⟩
  rintro w (a|a)
  · exact Or.inl a.1
  exact Or.inr a.1

end
end Tame.Level

end
