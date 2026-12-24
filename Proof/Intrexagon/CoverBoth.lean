module

public import Intrexagon.CoverTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

theorem MiddlePush.ends (w : MiddlePush f L l r R u z F M)
    (h : PairFrame f L l r R) (e : i ∈ ({l,r} : Set ℝ)) : (M ∘ f) i = f i := by
  apply w.outer
  · apply h.middle
    rcases e with g|g
    · rw [g]
      exact left_mem_Icc.mpr h.gap.le
    rw [mem_singleton_iff.mp g]
    exact right_mem_Icc.mpr h.gap.le
  exact fun a => e.elim (fun b => a.1.ne b.symm) (fun b => a.2.ne (mem_singleton_iff.mp b))

theorem OriginalOver.keep (o : OriginalOver J K p f I v) (c : ContinuousOn f I)
    (fixed : ∀ᶠ w in 𝓝 v, ∀ x : Strip, x.2 = w → M x = x) :
    OriginalOver J K p (M ∘ f) I v := by
  intro i m h
  have k : (f i).2 = v ∨ proj J K p i = v := by
    apply h.imp_left
    change (M (f i)).2 = v → _
    intro e
    have a := M.injective (fixed.self_of_nhds _ e)
    exact (congrArg Prod.snd a).symm.trans e
  have b := o i m k
  have g : (f i).2 = v := k.elim id (fun y =>
    (congrArg Prod.snd (b.self_of_nhdsWithin m)).trans y)
  rw [← g] at fixed
  filter_upwards [(c.snd i m).eventually fixed,b] with j u p using (u _ rfl).trans p

theorem two_windows (f : ℝ → Strip) (I : Set ℝ) (u v : Z) :
    ∃ F, IsClosed F ∧ Tame.Clear.Free f I F u ∧
      (v ≠ u → ∀ᶠ w in 𝓝 v, ∀ x : Strip, x.2 = w → x ∈ F) := by
  by_cases e : v = u
  · exact ⟨∅,isClosed_empty,fun _ _ h => h.elim,fun n => (n e).elim⟩
  obtain ⟨ρ,pos,lt⟩ := exists_between (dist_pos.mpr (Ne.symm e))
  refine ⟨Prod.snd ⁻¹' closedBall v ρ, isClosed_closedBall.preimage continuous_snd,?_,?_⟩
  · intro i hi
    simp only [mem_preimage,hi.2,mem_closedBall,not_le]
    exact lt
  intro _
  filter_upwards [closedBall_mem_nhds v pos] with w y x a
  exact (show x.2 ∈ closedBall v ρ by rw [a]; exact y)

theorem MiddleData.both (h : MiddleData J K p L l t r R f)
    (pr : CoveredSide J K p (Ioo l r) (wings L l r R))
    (ol : OriginalOver J K p f (Icc L R) (f l).2)
    (or' : OriginalOver J K p f (Icc L R) (f r).2) : OpenLow f L l r R := by
  obtain ⟨F,cf,e,s⟩ := two_windows f (Icc L R) (f l).2 (f r).2
  apply OpenLow.seq
  intro δ pos
  obtain ⟨z,M,sm,w⟩ := h.push pr ol cf e pos
  have g := w.next h
  have left := w.ends h.frame (i := l) (Or.inl rfl)
  have right := w.ends h.frame (i := r) (Or.inr rfl)
  have y : (f l).2 ∉ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R) :=
    fun t => (w.shrinks h.frame t).2 rfl
  refine ⟨M,w.approx,sm,?_⟩
  by_cases eq : (f r).2 = (f l).2
  · apply g.frame.clear g.weak
    · rwa [left]
    rwa [right,eq]
  have o : OriginalOver J K p (M ∘ f) (Icc L R) (f r).2 :=
    or'.keep h.frame.cont (by
      filter_upwards [s eq] with x m a b using w.fixed (m a b))
  apply OpenLow.seq
  intro ε pe
  obtain ⟨b,N,sn,d⟩ := g.push pr o isClosed_empty (fun _ _ a => a.elim) pe
  have k := d.next g
  refine ⟨N,d.approx,sn,k.frame.clear k.weak ?_ ?_⟩
  · rw [d.ends g.frame (Or.inl rfl),left]
    exact fun a => y (d.shrinks g.frame a).1
  rw [d.ends g.frame (Or.inr rfl),right]
  exact fun a => (d.shrinks g.frame a).2 rfl

theorem Covered.ordinary (q : Covered J K p .plane L l t r R)
    (x : ordinate J K p l ≠ 0) (y : ordinate J K p r ≠ 0) :
    FinishMiddle J K p .plane L l t r R := by
  intro _ f h
  apply h.both (q.protect h.target h.survey x y)
  · rw [h.cuts l (.inl rfl)]
    exact h.read l (.inl rfl) x
  rw [h.cuts r (.inr rfl)]
  exact h.read r (.inr rfl) y

end
end Tame.Level

end
