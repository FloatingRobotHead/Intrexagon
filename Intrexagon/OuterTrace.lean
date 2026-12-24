module

public import Intrexagon.UpperRestore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {P D : Set ℝ} {δ : ℝ} {u v : Z}

variable {w z₀ ρ : ℝ} {X : Set Z}

def aboveTrace (g : ℝ → Strip) (P : Set ℝ) (w : ℝ) :=
  Tip.shadow g {i ∈ P | w ≤ (g i).1}

theorem _root_.Tame.Clear.Clearance.avoids {X E T : Set Z} {u : Z} {G : Z ≃ₜ Z} {d : ℝ}
    (h : Clearance u X E T d G) (hit : u ∈ E) (v) (hv : v ∈ X) : G v ≠ u := by
  intro e
  have m : G v ∈ E := e.symm ▸ hit
  have vu := (h.stays v hv m).1.symm.trans e
  subst v
  exact h.cut m

theorem PairFrame.clear_tip (h : PairFrame g L l r R) {x y : ℝ} {E : Set Z} {U : Set ℝ}
    (lt : x < y) (last : x = r ∨ y = r) (inside : Icc x y ⊆ Icc L R)
    (kd : IsCompact D) (inc : D ⊆ Icc L R)
    (core : ∀ᶠ v in 𝓝 (g r).2, v ∈ E → v ∈ Tip.shadow g D) (hit : (g r).2 ∈ E)
    (region : ∀ j ∈ D, ∀ᶠ s in 𝓝[Icc L R] j, s ∈ U)
    (good : ∀ᶠ i in 𝓝[Icc x y] r, ((g i).2 = (g r).2 → i = r) ∧
      ∀ j ∈ U, (g i).2 = (g j).2 → (g i).2 = (g r).2) :
    ∃ X, (∀ᶠ i in 𝓝[Icc x y] r, (g i).2 ∈ X) ∧ (g r).2 ∈ X ∧
      ∀ δ > 0, ∃ G, Clearance (g r).2 X E {(g r).2} δ G ∧ G (g r).2 ∉ ({(g r).2} : Set Z) := by
  have m : r ∈ Icc x y := last.elim (fun e => e ▸ left_mem_Icc.mpr lt.le)
    (fun e => e ▸ right_mem_Icc.mpr lt.le)
  obtain ⟨a,b,ab,sub,n,k⟩ := Tip.window lt m good
  have mr := mem_of_mem_nhdsWithin m n
  let X := Tip.shadow g (Icc a b)
  have mx : (g r).2 ∈ X := ⟨_,mr,rfl⟩
  have edge : a = r ∨ b = r := last.imp
    (fun e => le_antisymm mr.1 (e.symm.trans_le (sub (left_mem_Icc.mpr ab.le)).1))
    (fun e => le_antisymm ((sub (right_mem_Icc.mpr ab.le)).2.trans_eq e) mr.2)
  have sx : Tip.SoleTip X (g r).2 :=
    ⟨_,a,r,b,ab,edge,h.cont.snd.mono (sub.trans inside),rfl,rfl,fun _ q => (k _ q).1⟩
  refine ⟨X,?_,mx,fun δ pos => local_clearance core ?_ pos⟩
  · filter_upwards [n] with i mi using ⟨i,mi,rfl⟩
  intro γ d
  have near (i) (mi : i ∈ D) :
      ∀ᶠ j in 𝓝[Icc L R] i, (g j).2 ∈ X → (g j).2 = (g r).2 := by
    filter_upwards [region i mi] with j mj
    rintro ⟨s,q,e⟩
    exact e.symm.trans ((k s q).2 _ mj e)
  obtain ⟨G,u⟩ := straight_trace h.whole h.cont (h.thin _) kd inc sx mx near {(g r).2} d
  exact ⟨G,u,fun e => u.cut ((mem_singleton_iff.mp e).symm ▸ core.self_of_nhds hit)⟩

theorem OuterClean.tip (h : OuterClean g L l r R z₀) (bw : (g r).1 < w)
    (hit : (g r).2 ∈ aboveTrace g (Ioo l r) w) :
    ∃ X, (∀ᶠ i in 𝓝[Icc r R] r, (g i).2 ∈ X) ∧ (g r).2 ∈ X ∧
      ∀ δ > 0, ∃ G, Clearance (g r).2 X (aboveTrace g (Ioo l r) w) {(g r).2} δ G ∧
        G (g r).2 ∉ ({(g r).2} : Set Z) := by
  have sub : Icc r R ⊆ Icc L R := Icc_subset_Icc (h.frame.left.trans h.frame.gap).le le_rfl
  have c := h.frame.cont.mono sub
  have m := left_mem_Icc.mpr h.frame.right.le
  obtain ⟨a,p,y⟩ := exists_between (lt_min bw h.high)
  obtain ⟨aw,az⟩ := lt_min_iff.mp y
  obtain ⟨D,kd,s,t⟩ := h.frame.trace_core h.joint h.frame.pieces.first
    (fun _ m => middle_away (closure_minimal Ioo_subset_Icc_self isClosed_Icc m))
    (isClosed_Ici (a := w)) bw.not_ge
  have inc : D ⊆ Icc L R := fun _ e => h.frame.pieces.first (s e).1
  refine h.frame.clear_tip (U := {j ∈ Ioo l r | a < (g j).1}) h.frame.right (.inl rfl)
    sub kd inc t hit ?_ ?_
  · intro i mi
    exact (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (s mi).1))).and
      ((h.frame.cont.fst i (inc mi)).eventually (lt_mem_nhds (aw.trans_le (s mi).2)))
  filter_upwards [self_mem_nhdsWithin,(c.fst _ m).eventually (gt_mem_nhds p),
    (c.snd _ m).eventually h.clear] with i mi y clear
  rcases mi.1.eq_or_lt with e|e
  · subst i; exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  have q : i ∈ wings L l r R := .inr ⟨e,mi.2⟩
  exact ⟨fun eq => ((h.low i q eq).not_gt (y.trans az)).elim,
    fun j hj eq => clear ⟨j,⟨hj.1,i,q,y.trans hj.2,eq.symm⟩,eq.symm⟩⟩

end
end Tame.Level

end
