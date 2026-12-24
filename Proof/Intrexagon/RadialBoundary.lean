module

public import Intrexagon.AngularGeneric

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle.Radial
open Set Filter Topology Placed Chord Support
noncomputable section

variable {O A B : Pt} {H : Set Pt} {m w x y z a b : ℝ}

def slope (O A : Pt) := (A.2-O.2)/(A.1-O.1)
def row (O : Pt) (m x : ℝ) : Pt := (x,O.2+m*(x-O.1))
def error (O : Pt) (m : ℝ) (A : Pt) := A.2 - (O.2 + m * (A.1-O.1))

theorem slope_ct (n : A.1 ≠ O.1) : ContinuousAt (slope O) A := by
  unfold slope
  have := sub_ne_zero.mpr n
  fun_prop

theorem row_slope (n : A.1 ≠ O.1) : row O (slope O A) A.1 = A := by
  simp [row,slope,div_mul_cancel₀ _ (sub_ne_zero.mpr n)]

theorem error_eq (n : A.1 ≠ O.1) :
    error O m A = (slope O A - m)*(A.1-O.1) := by
  unfold error slope
  rw [sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr n)]
  ring

theorem interior_line (c : Convex ℝ H) (h : (interior H).Nonempty)
    (u : A ∈ H) (v : B ∈ H) (i : error O m A < 0) (j : 0 < error O m B) :
    ∃ w, row O m w ∈ interior H := by
  have f : Continuous (error O m) := by unfold error; fun_prop
  have sub : H ⊆ closure (interior H) :=
    subset_closure.trans (c.closure_interior_eq_closure_of_nonempty_interior h).symm.subset
  obtain ⟨x,l,r⟩ := mem_closure_iff.mp (sub u) _ (isOpen_lt f (continuous_const (y := 0))) i
  obtain ⟨y,k,z⟩ := mem_closure_iff.mp (sub v) _ (isOpen_lt (continuous_const (y := 0)) f) j
  obtain ⟨t,a,e⟩ := c.interior.isPreconnected.intermediate_value r z f.continuousOn
    (show (0:ℝ) ∈ Icc (error O m x) (error O m y) from
      ⟨le_of_lt l,le_of_lt k⟩)
  have r : row O m t.1 = t := Prod.ext rfl (sub_eq_zero.mp e).symm
  exact ⟨t.1,r.symm ▸ a⟩

theorem between (c : Convex ℝ H) (u : row O m x ∈ H) (k : row O m w ∈ interior H)
    (l : x < y ∧ y < w ∨ w < y ∧ y < x) : row O m y ∈ interior H := by
  have hy : y ∈ openSegment ℝ x w := by
    rcases l with h|h
    · exact Ioo_subset_openSegment h
    rw [openSegment_symm]
    exact Ioo_subset_openSegment h
  obtain ⟨a,b,ha,hb,s,rfl⟩ := hy
  apply c.openSegment_self_interior_subset_interior u k
  refine ⟨a,b,ha,hb,s,Prod.ext rfl ?_⟩
  simp only [row,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  linear_combination (O.2-m*O.1)*s

theorem same_branch (c : Convex ℝ H) (i : A ∈ H) (j : B ∈ H)
    (hi : A ∉ interior H) (hj : B ∉ interior H)
    (a : A.1 ≠ O.1) (b : B.1 ≠ O.1) (e : slope O A = slope O B)
    (k : row O (slope O A) w ∈ interior H)
    (l : (A.1 < w ∧ B.1 < w) ∨ (w < A.1 ∧ w < B.1)) : A = B := by
  have p := row_slope a
  have q := row_slope b
  rw [← e] at q
  rcases lt_trichotomy A.1 B.1 with ab|ab|ab
  · rcases l with h|h
    · exact (hj (q ▸ between c (p.symm ▸ i) k (Or.inl ⟨ab,h.2⟩))).elim
    exact (hi (p ▸ between c (q.symm ▸ j) k (Or.inr ⟨h.1,ab⟩))).elim
  · rw [ab] at p
    exact p.symm.trans q
  rcases l with h|h
  · exact (hi (p ▸ between c (q.symm ▸ j) k (Or.inl ⟨ab,h.1⟩))).elim
  exact (hj (q ▸ between c (p.symm ▸ i) k (Or.inr ⟨h.2,ab⟩))).elim

end
end Tame.Angle.Radial

end
