module

public import Intrexagon.OrdinaryBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j l x z u w L R : ℝ}

def ActivePair (J : Camera) (K : Knot) (p i j : ℝ) :=
  StraddleB J K p .plane i j ∨ StraddleF J K p .plane i j

theorem ActivePair.same (h : ActivePair J K p i j) : proj J K p i = proj J K p j :=
  h.elim (fun e => e.bond.same.symm) (fun e => e.bond.same)

theorem ActivePair.back (h : ActivePair J K p i j) :
    ActivePair J K.back (-p) (backwards j) (backwards i) :=
  h.elim (fun e => Or.inr e.back) Or.inl

structure OrdArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop extends Target J K p L t R where
  core : OrdinaryBase J K p
  off : ∀ i ∈ Icc L R, ordinate J K p i ≠ 0
  bounds : ∃ a b : ℚ, L = (a:ℝ) ∧ R = (b:ℝ)

def QuietAxis (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ i ∈ Icc L R, ∀ j ∈ Icc L R, i < j → ActivePair J K p i j →
    proj J K p i ≠ proj J K p t

def IsolatedAxis (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ i ∈ Icc L R, proj J K p i = proj J K p t → i = t

theorem IsolatedAxis.quiet (h : IsolatedAxis J K p L t R) : QuietAxis J K p L t R :=
  fun i mi j mj ij a eq => ij.ne ((h i mi eq).trans (h j mj (a.same.symm.trans eq)).symm)

theorem OrdArc.back (h : OrdArc J K p L t R) :
    OrdArc J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨h.toTarget.back,h.core.back,?_,?_⟩
  · intro i m
    have n := h.off (backwards i) (reverse_icc m)
    simpa only [back_back] using (back_ordinate J K p (backwards i)).trans_ne n
  obtain ⟨a,b,ea,eb⟩ := h.bounds
  exact ⟨-1-b,-1-a,by simp [backwards,eb],by simp [backwards,ea]⟩

theorem QuietAxis.back (h : QuietAxis J K p L t R) :
    QuietAxis J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  intro i mi j mj l u e
  have a : ActivePair J K p (backwards j) (backwards i) := by
    simpa only [back_twice,neg_neg] using u.back
  apply h _ (reverse_icc mj) _ (reverse_icc mi) (back_order l) a
  have g := u.same.symm.trans e
  rwa [proj_backwards,reverse_proj] at g

theorem OrdArc.limitB (h : OrdArc J K p L t R) (li : L ≤ i) (ij : i < j) (jr : j ≤ R)
    (m : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p .plane w.1 w.2) :
    StraddleB J K p .plane i j := by
  have mi : i ∈ Icc L R := ⟨li,ij.le.trans jr⟩
  exact straddle_limit h.core.faithful (h.live _ mi) (h.live _ ⟨li.trans ij.le,jr⟩) ij (h.small li jr)
    (fun z => (h.off _ mi (z.resolve_right (by rintro ⟨⟩))).elim) m

theorem OrdArc.limitF (h : OrdArc J K p L t R) (li : L ≤ i) (ij : i < j) (jr : j ≤ R)
    (m : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleF J K p .plane w.1 w.2) :
    StraddleF J K p .plane i j :=
  h.back.limitB (sub_le_sub_left jr _) (sub_lt_sub_left ij _) (sub_le_sub_left li _)
    (reverse_near.frequently m)

theorem OrdArc.limit (h : OrdArc J K p L t R) (li : L ≤ i) (ij : i < j) (jr : j ≤ R)
    (m : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), ActivePair J K p w.1 w.2) :
    ActivePair J K p i j :=
  (frequently_or_distrib.mp m).imp (h.limitB li ij jr) (h.limitF li ij jr)

end
end Tame.Level

end
