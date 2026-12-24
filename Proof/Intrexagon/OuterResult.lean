module

public import Intrexagon.OuterTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y z L l r R : ℝ} {g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip}
  {v : Z}

variable {γ ρ w : ℝ} {G : Z ≃ₜ Z} {X : Set Z}

section
variable (s : Align g (Icc L R) univ (Ioo z w) (wall (g r).2 δ) (g r).2 γ ρ G M)
include s

theorem _root_.Tame.Clear.Align.inside (m : (M (g i)).2 ∈ closedBall (g r).2 γ) :
    (g i).2 ∈ closedBall (g r).2 γ := by
  by_cases a : (g i).2 ∈ ball (g r).2 γ
  · exact ball_subset_closedBall a
  rwa [s.outside _ a] at m

theorem _root_.Tame.Clear.Align.acts (mi : i ∈ Icc L R) (b : (M (g i)).2 ∈ closedBall (g r).2 γ)
    (m : (g i).1 ∈ Ioo z w) : (M (g i)).2 = G (g i).2 :=
  (s.site _ mi (closedBall_subset_ball s.lt (s.inside b))
    (subset_closure m)).2.2.self_of_nhdsWithin mi

theorem _root_.Tame.Clear.Align.shifted (h : PairFrame g L l r R) (d : 0 < γ)
    (mark : (g r).1 ∈ Ioo z w) (miss : G (g r).2 ≠ (g r).2) :
    PairFrame (M ∘ g) L l r R ∧
    ((M (g r)).2 ∈ ball (g r).2 γ ∧ (M (g r)).2 ≠ (g r).2) ∧
    Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 z ∧ Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 w := by
  have c : (M (g r)).2 ∈ ball (g r).2 γ := s.stays.mpr (mem_ball_self d)
  have e := s.acts h.cuts.2 (ball_subset_closedBall c) mark
  have zw := mark.1.trans mark.2
  have free (i) (m : i ∈ Icc L R) (y : (M (g i)).2 = (g r).2)
      (a : (M (g i)).1 ∈ Icc z w) : (M (g i)).1 ∈ Ioo z w := by
    have b : (M (g i)).2 ∈ ball (g r).2 γ := y.symm ▸ mem_ball_self d
    rw [s.height] at a ⊢
    exact (s.site _ m (ball_subset_ball s.lt.le (s.stays.mp b))
      (by rw [closure_Ioo zw.ne]; exact a)).2.1
  refine ⟨h.moved ?_,⟨c,e.trans_ne miss⟩,?_,?_⟩
  · apply thin_of_changed ordConnected_Icc h.thin
    intro i mi ne
    exact ⟨_,((s.inspect h.cont mi).resolve_left (fun x => ne (x.at_point mi))).2.2⟩
  · intro i m y a
    exact a.symm.not_lt (free i m y (a.symm ▸ left_mem_Icc.mpr zw.le)).1
  intro i m y a
  exact a.not_lt (free i m y (a.symm ▸ right_mem_Icc.mpr zw.le)).2
end

def outerClosed (L l r R : ℝ) := Icc L l ∪ Icc r R

theorem wings_closed_in : wings L l r R ⊆ outerClosed L l r R :=
  union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self

theorem PairFrame.shift_tip {D V : Set ℝ} {E : Set Z} (h : PairFrame g L l r R)
    (pos : 0 < δ) (mark : (g r).1 ∈ Ioo z w)
    (room : ∀ s ∈ visits g (Icc L R) (g r).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w)
    (clean : ∀ᶠ v in 𝓝 (g r).2, v ∈ ErrorFootprint g (Ioo l r) (wings L l r R) → v = (g r).2)
    (kd : IsCompact D) (sub : D ⊆ Icc L R) (op : IsOpen V) (away : Disjoint V (Ioo z w))
    (side : ∀ i ∈ D, i ≠ r → (g i).2 = (g r).2 → (g i).1 ∈ V)
    (tip : ∀ᶠ i in 𝓝[D] r, (g i).2 ∈ X)
    (hit : (g r).2 ∈ E)
    (plan : ∀ d > 0, ∃ G, Clearance (g r).2 X E {(g r).2} d G ∧ G (g r).2 ∉ ({(g r).2} : Set Z))
    (pairs : let test (i j : ℝ) := i ∈ D ∧ ((g i).1 ∈ V → (g j).1 ∈ V) ∧
        ((g i).1 ∈ Ioo z w → (g j).1 ∉ Ioo z w → (g j).2 ∈ E)
      ∀ i ∈ Ioo l r, ∀ j ∈ wings L l r R, (g j).1 < (g i).1 → test i j ∨ test j i) :
    ∃ γ M, Horizontal (wall (g r).2 δ) M ∧ PairFrame (M ∘ g) L l r R ∧
      EqOn M id (wall (g r).2 γ) ∧ ((M (g r)).2 ∈ ball (g r).2 γ ∧ (M (g r)).2 ≠ (g r).2) ∧
      (∀ v ∈ closedBall (g r).2 γ, v ∈ ErrorFootprint (M ∘ g) (Ioo l r) (wings L l r R) →
        v = (g r).2) ∧
      (∀ i ∈ D, (M (g i)).2 = (g r).2 → (M (g i)).1 ∈ V) ∧
      (∀ x : Strip, x.1 ∈ V → M x = x) ∧
      Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 z ∧ Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 w := by
  obtain ⟨a,pa,disk⟩ := tip_disk kd (h.cont.mono sub) op mark side tip
  obtain ⟨d,pd,ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp clean
  obtain ⟨γ,ρ,G,M,s,pg,ga,gd,push,miss⟩ := lift_tip h.cont room plan (wall_safe pos) pa pd
  obtain ⟨frame,move,lo,hi⟩ := s.shifted h pg mark miss
  have fixed (x : Strip) (v : x.1 ∈ V) := s.off x (fun y => disjoint_left.mp away v y)
  have in_disk (i) (m : i ∈ D) (b : (M (g i)).2 ∈ closedBall (g r).2 γ) :=
    disk i m (closedBall_subset_ball ga (s.inside b))
  refine ⟨γ,M,⟨s.approx,s.height,s.fixed⟩,frame,fun _ => s.outside _,move,?_,?_,fixed,lo,hi⟩
  · rintro _ m ⟨i,⟨mi,j,mj,lt,e⟩,rfl⟩
    simp only [Function.comp_apply,s.height] at lt e m ⊢
    have n : (M (g j)).2 ∈ closedBall (g r).2 γ := e ▸ m
    have old (eq : (g i).2 = (g j).2) : (g i).2 = (g r).2 :=
      ok (closedBall_subset_closedBall gd.le (s.inside m)) ⟨i,⟨mi,j,mj,lt,eq⟩,rfl⟩
    have same {i j : ℝ} (mi : i ∈ Icc L R) (mj : j ∈ Icc L R) (ne : i ≠ r)
        (m : (M (g i)).2 ∈ closedBall (g r).2 γ) (n : (M (g j)).2 ∈ closedBall (g r).2 γ)
        (e : (M (g i)).2 = (M (g j)).2)
        (old : (g i).2 = (g j).2 → (g i).2 = (g r).2)
        (t : i ∈ D ∧ ((g i).1 ∈ V → (g j).1 ∈ V) ∧
          ((g i).1 ∈ Ioo z w → (g j).1 ∉ Ioo z w → (g j).2 ∈ E)) :
        (M (g i)).2 = (g r).2 := by
      rcases in_disk i t.1 m with v|⟨a,x⟩
      · rw [fixed _ v,fixed _ (t.2.1 v)] at e
        rw [fixed _ v]
        exact old e
      have act := s.acts mi m a
      apply (disjoint_left.mp away (side _ t.1 ne (old ?_)) a).elim
      by_cases b : (g j).1 ∈ Ioo z w
      · exact G.injective (act.symm.trans (e.trans (s.acts mj n b)))
      rw [s.off _ b] at e
      have y := e.symm.trans act
      exact (push.stays _ x (y ▸ t.2.2 a b)).1.symm.trans y.symm
    rcases pairs i mi j mj lt with t|t
    · exact same (h.pieces.first mi) (h.pieces.last mj) mi.2.ne m n e old t
    exact e.trans (same (h.pieces.last mj) (h.pieces.first mi) (h.not_cut mj (.inr rfl)).symm
      n m e.symm (fun v => v.trans (old v.symm)) t)
  intro i mi eq
  rw [s.height]
  have b : (M (g i)).2 ∈ closedBall (g r).2 γ := eq.symm ▸ mem_closedBall_self pg.le
  rcases in_disk i mi b with v|⟨a,x⟩
  · exact v
  exact (push.avoids hit _ x ((s.acts (sub mi) b a).symm.trans eq)).elim

end
end Tame.Level

end
