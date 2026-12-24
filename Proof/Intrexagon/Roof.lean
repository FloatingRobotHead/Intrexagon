module

public import Intrexagon.Height

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Vertical
open Set
noncomputable section

variable {M : Type*} [MetricSpace M]
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
  {B : Type*} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
  {f : A → M} {g : B → M} {z : A → ℝ} {w : B → ℝ}

def Separates (f : A → M) (z : A → ℝ) (g : B → M) (w : B → ℝ) (r : M → ℝ) :=
  (∀ i, z i ≤ r (f i) ∧ (z i = r (f i) → ∃ j, g j = f i ∧ w j = z i)) ∧
  (∀ j, r (g j) ≤ w j ∧ (r (g j) = w j → ∃ i, f i = g j ∧ z i = w j))

theorem roof (cf : Continuous f) (cz : Continuous z) (cg : Continuous g) (cw : Continuous w)
    (order : ∀ i j, f i = g j → z i ≤ w j) :
    ∃ r : M → ℝ, Continuous r ∧ Separates f z g w r := by
  have d : Data f z z := ⟨cf,cz,cz,fun _ _ _ => Iff.rfl⟩
  have e : Data g w w := ⟨cg,cw,cw,fun _ _ _ => Iff.rfl⟩
  obtain ⟨U,hu⟩ := (isCompact_range cz).bddAbove
  obtain ⟨L,hl⟩ := (isCompact_range cw).bddBelow
  let a (u : M) (s : ℝ) := cost f z z u U s
  let b (u : M) (s : ℝ) := cost g w w u s L
  have p : Prices a b := by
    refine ⟨d.cost_cont continuous_fst continuous_const continuous_snd,
      e.cost_cont continuous_fst continuous_snd continuous_const,
      fun _ _ => d.nonneg _ _ _,fun _ _ => e.nonneg _ _ _,fun x => d.increasing x U,
      fun x => e.decreasing x L,?_,?_,?_⟩
    · intro x r s rs az bz
      obtain ⟨i,fi,_,hi⟩ := d.cost_zero.mp az
      obtain ⟨j,gj,hj,_⟩ := e.cost_zero.mp bz
      exact rs.not_ge (hi.trans ((order i j (fi.trans gj.symm)).trans hj))
    · intro x R
      simpa only [zero_add,a] using d.upper x U 0 R
    · intro x R
      simpa only [zero_add,b] using e.lower x L 0 R
  obtain ⟨r,c,h⟩ := p.solve
  have eq (x : M) : a x (r x) = 0 ↔ b x (r x) = 0 := by
    have bal := (h x (r x)).mpr rfl
    unfold Balance at bal
    rw [← bal,mul_eq_zero,or_iff_right (Real.exp_pos _).ne']
  refine ⟨r,c,?_,?_⟩
  · intro i
    have le (u : r (f i) ≤ z i) : ∃ j, g j = f i ∧ w j ≤ r (f i) := by
      have hb := (eq (f i)).mp (d.cost_zero.mpr ⟨i,rfl,hu (mem_range_self _),u⟩)
      obtain ⟨j,gj,hj,_⟩ := e.cost_zero.mp hb
      exact ⟨j,gj,hj⟩
    refine ⟨le_of_not_gt ?_,?_⟩
    · intro lt
      obtain ⟨j,gj,hj⟩ := le lt.le
      exact lt.not_ge ((order i j gj.symm).trans hj)
    · intro zt
      obtain ⟨j,gj,hj⟩ := le zt.ge
      exact ⟨j,gj,le_antisymm (hj.trans_eq zt.symm) (order i j gj.symm)⟩
  · intro j
    have le (u : w j ≤ r (g j)) : ∃ i, f i = g j ∧ r (g j) ≤ z i := by
      have ha := (eq (g j)).mpr (e.cost_zero.mpr ⟨j,rfl,u,hl (mem_range_self _)⟩)
      obtain ⟨i,fi,_,hi⟩ := d.cost_zero.mp ha
      exact ⟨i,fi,hi⟩
    refine ⟨le_of_not_gt ?_,?_⟩
    · intro lt
      obtain ⟨i,fi,hi⟩ := le lt.le
      exact lt.not_ge (hi.trans (order i j fi))
    · intro zt
      obtain ⟨i,fi,hi⟩ := le zt.ge
      exact ⟨i,fi,le_antisymm (order i j fi) (zt.ge.trans hi)⟩

end
end Tame.Vertical

end
