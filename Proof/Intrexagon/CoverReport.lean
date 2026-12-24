module

public import Intrexagon.CoverChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem LeftCover.nonfull (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (n : ¬ Full (level J K p k) d l) :
    CanMoveWing J K p k (Ioo l r) (Ico L l) ∧
      ∀ s, ¬ Facing (orients s (level J K p k)) (Ioo l r) l := by
  obtain ⟨s,u,y,a⟩ := active_side (h.active.act e h.signed) n
  have quiet := Initial.quiet_right (r := r) u a
  refine ⟨?_,quiet⟩
  have rule : OpenRule J K p k (Ioo l d) (Ico L l) s := by
    intro i mi j mj f eq g
    have lk := h.active.bond.link f (h.ordered mi (h.extend mj)) e eq
    exact h.survey.absent (h.anchor.initial_guard lk u y g)
  by_contra no
  rcases rule.reach h.reach no with v|⟨rfl,_,v⟩
  · exact quiet _ v.2
  apply n
  have opp : Far (orients (!s) (level J K p k)) r l := Or.inl v.plus
  cases s with
  | true => exact ⟨y,opp⟩
  | false => exact ⟨opp,y⟩

theorem LeftCover.full_rule (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (z : Full (level J K p k) d l)
    (x : ∃ a ∈ Ioo l d, 0 < orients s (level J K p k) a) :
    OpenRule J K p k (Ioo l d) (Ioo (p-1) l) s := by
  obtain ⟨a,ma,y⟩ := x
  intro i mi j mj f eq g
  have lk := h.active.bond.link f (h.ordered mi mj) e eq
  exact h.survey.absent (h.anchor.full_guard lk z g ma y)

theorem LeftCover.wide (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (z : Full (level J K p k) d l)
    (q : TwoDepartures (level J K p k) (Ioo l r)) :
    WideRules J K p k (Ioo l r) (Ico L l) := by
  refine ⟨Ioo (p-1) l,by rw [isOpen_Ioo.interior_eq]; exact h.extend,?_⟩
  intro s
  obtain ⟨x,m,y⟩ := q s
  have a := Ioo_subset_Ioo (le_refl l) h.reach
  exact (h.full_rule (s := s) e z ⟨x,a m,y⟩).shrink a Subset.rfl

theorem LeftCover.resists (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (z : Full (level J K p k) d l)
    (no : ¬ CanMoveWing J K p k (Ioo l r) (Ico L l)) :
    Resists J K p k (Ioo l r) (Ico L l) l r := by
  let occurs (s) := ∃ x ∈ Ioo l d, 0 < orients s (level J K p k) x
  have flip (s) (a : occurs s) : Clashes J K p k l r d s :=
    ((h.full_rule (s := s) e z a).shrink Subset.rfl h.extend).reach h.reach no
  have more (s) (a : occurs s) : occurs (!s) := by
    have t (c) (v : Facing (orients (!s) (level J K p k)) (Ioo l r) c) : occurs (!s) := by
      obtain ⟨x,m,y⟩ := v.exists
      exact ⟨x,Ioo_subset_Ioo le_rfl h.reach m,y⟩
    exact (flip s a).elim (fun u => t _ u.2) (fun u => t _ u.2.2)
  have all (s) : occurs s := by
    obtain ⟨x,m,y⟩ := (h.active.act e h.signed).gap
    rcases y.lt_or_gt with a|a
    · have q : occurs false := ⟨x,m,by simpa [orients] using a⟩
      cases s
      · exact q
      exact more false q
    have q : occurs true := ⟨x,m,a⟩
    cases s
    · exact more true q
    exact q
  refine ⟨e,?_,?_⟩
  · intro s
    have v := flip (!s) (all _)
    rw [Clashes,Bool.not_not] at v
    rcases v with g|⟨rfl,_,f⟩
    · exact Or.inl g.2
    exact Or.inr ⟨h.active.bond.same.symm,f⟩
  intro j mj b er s f
  rcases h.reach.eq_or_lt with a|a
  · rw [a]; exact h.active.bond.same.symm
  have rule := h.full_rule (s := !s) e z (all _)
  have miss := (not_or.mp (rule _ ⟨h.gap,a⟩ _ (h.extend mj) b er)).2
  exact (miss (by simpa only [orients_not,minus_neg] using f.plus)).elim

theorem LeftCover.report (h : LeftCover J K p t m k w L l r d R) :
    WingReport J K p k (Ioo l r) (Ico L l) l r := by
  by_cases e : ordinate J K p l = k
  · by_cases z : Full (level J K p k) d l
    · exact ⟨or_iff_not_imp_left.mpr (h.resists e z),fun _ t => .inl (h.wide e z t)⟩
    have u := h.nonfull e z
    exact ⟨.inl u.1,fun _ _ => .inr u⟩
  exact ⟨.inl (h.off e),fun a => (e a).elim⟩

end
end Tame.Level

end
