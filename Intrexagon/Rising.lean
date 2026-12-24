module

public import Intrexagon.PLLimit
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V]

structure Rising (F : (ℝ × V) ≃ₜ (ℝ × V)) : Prop where
  base : ∀ x, (F x).2 = x.2
  lt : ∀ x y, x.2 = y.2 → x.1 < y.1 → (F x).1 < (F y).1

namespace Rising
variable {F G : (ℝ × V) ≃ₜ (ℝ × V)}

theorem iff_lt (f : Rising F) (x y : ℝ × V) (h : x.2 = y.2) :
    (F x).1 < (F y).1 ↔ x.1 < y.1 := by
  refine ⟨fun e => ?_,f.lt x y h⟩
  rcases lt_trichotomy x.1 y.1 with a|a|a
  · exact a
  · exact ((congrArg (fun p => (F p).1) (Prod.ext a h)).not_lt e).elim
  exact (f.lt y x h.symm a).not_ge e.le |>.elim

theorem symm (f : Rising F) : Rising F.symm := by
  have r (x : ℝ × V) : (F.symm x).2 = x.2 := by
    simpa using (f.base (F.symm x)).symm
  refine ⟨r,fun x y e h => ?_⟩
  apply (f.iff_lt _ _ (by rw [r,r,e])).mp
  simpa using h

theorem le (f : Rising F) (x y : ℝ × V) (e : x.2 = y.2) :
    (F x).1 ≤ y.1 ↔ x.1 ≤ (F.symm y).1 := by
  rw [← not_lt,← not_lt,← f.iff_lt (F.symm y) x
    ((f.symm.base y).trans e.symm),F.apply_symm_apply]

theorem lt_inv (f : Rising F) (x y : ℝ × V) (e : x.2 = y.2) :
    (F x).1 < y.1 ↔ x.1 < (F.symm y).1 := by
  rw [← f.iff_lt x (F.symm y) (e.trans (f.symm.base y).symm), F.apply_symm_apply]

variable [NormedSpace ℝ V]

theorem join (f : Rising F) (g : Rising G) (pf : Both F) (pg : Both G) :
    ∃ H : (ℝ × V) ≃ₜ (ℝ × V), Rising H ∧ Both H ∧
      (∀ x, (H x).1 = max (F x).1 (G x).1) ∧
      ∀ y, (H.symm y).1 = min (F.symm y).1 (G.symm y).1 := by
  let A (p : ℝ × V) := (max (F p).1 (G p).1,p.2)
  let B (p : ℝ × V) := (min (F.symm p).1 (G.symm p).1,p.2)
  have leq (x y : ℝ × V) (e : x.2 = y.2) : (A x).1 ≤ y.1 ↔ x.1 ≤ (B y).1 := by
    simp only [A,B,max_le_iff,le_min_iff,f.le x y e,g.le x y e]
  have ltq (x y : ℝ × V) (e : x.2 = y.2) : (A x).1 < y.1 ↔ x.1 < (B y).1 := by
    simp only [A,B,max_lt_iff,lt_min_iff,f.lt_inv x y e,g.lt_inv x y e]
  have left : Function.LeftInverse B A := by
    intro x
    exact Prod.ext (le_antisymm (le_of_not_gt fun bad =>
      lt_irrefl _ ((ltq x (A x) rfl).mpr bad)) ((leq x (A x) rfl).mp le_rfl)) rfl
  have right : Function.RightInverse B A := by
    intro x
    exact Prod.ext (le_antisymm ((leq (B x) x rfl).mpr le_rfl)
      (le_of_not_gt fun bad => lt_irrefl _ ((ltq (B x) x rfl).mp bad))) rfl
  have ca : Continuous A :=
    (F.continuous.fst.max G.continuous.fst).prodMk continuous_snd
  have cb : Continuous B :=
    (F.symm.continuous.fst.min G.symm.continuous.fst).prodMk continuous_snd
  have pa : Pieces A := pf.1.choose pg.1 (fun x => by
    rcases max_choice (F x).1 (G x).1 with h|h
    · exact Or.inl (Prod.ext h (f.base x).symm)
    exact Or.inr (Prod.ext h (g.base x).symm))
  have pb : Pieces B := pf.2.choose pg.2 (fun x => by
    rcases min_choice (F.symm x).1 (G.symm x).1 with h|h
    · exact Or.inl (Prod.ext h (f.symm.base x).symm)
    exact Or.inr (Prod.ext h (g.symm.base x).symm))
  refine ⟨⟨⟨A,B,left,right⟩,ca,cb⟩,⟨fun _ => rfl,?_⟩,⟨pa,pb⟩,fun _ => rfl,fun _ => rfl⟩
  intro x y e h
  exact max_lt_iff.mpr ⟨(f.lt x y e h).trans_le (le_max_left _ _),
    (g.lt x y e h).trans_le (le_max_right _ _)⟩

end Rising
end
end Tame.PL

end
