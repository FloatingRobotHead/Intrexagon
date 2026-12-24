module

public import Intrexagon.FrozenStage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c p k i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip} {s : Bool}

def ClosingEdge (f : ℝ → Strip) (P Q : Set ℝ) (b : ℝ) (F : Set Strip) :=
  ∀ i ∈ closure P, i ∈ P ∨ i = b ∨ (f i ∈ F ∧ ∀ j ∈ Q, (f i).2 ≠ (f j).2)

theorem simple_edge (h : ∀ i ∈ closure P, i ∈ P ∨ i = b) : ClosingEdge f P Q b F :=
  fun i m => (h i m).imp_right Or.inl

theorem FrozenStage.safe_low (h : FrozenStage J K p m M f I P Q F δ w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (sg : Signed m k) (a : ∀ j ∈ Q, j ∈ Ico L b)
    (c : ∀ i ∈ P, i ∈ Ioc b R ∧ front J K p i)
    (endP : ClosingEdge f P Q b F)
    (bw : b < w) (yb : ordinate J K p b = k) (fb : front J K p b)
    (split : w = R ∨ ordinate J K p w ≠ k)
    (pref : PrefixSign J K p k w s P Q) (mode : ¬ HighCase J K p L b k s)
    (m0 : j ∈ lowSet J K p k w P Q) : safeBelow (M ∘ f) P Q j (-weight s) := by
  obtain ⟨mj,x,mx,xw,yx,fx⟩ := m0
  have low : ∀ᶠ v in 𝓝 j, v ∈ Q → orients s (level J K p k) v ≤ 0 :=
    (not_frequently.mp (not_or.mp (pref x mx xw yx j mj fx)).1).mono
      (fun _ n _ => not_lt.mp n)
  have yj := fx.on.trans yx
  intro i mi lt eq
  have base : i ∈ P ∨ i = b := by
    rcases endP _ mi with y|y|⟨out,no⟩
    · exact Or.inl y
    · exact Or.inr y
    have stop : (M ∘ f) i = f i := h.move.fixed out
    rw [stop,h.move.lock (subset_closure mj)] at eq
    exact (no _ mj eq).elim
  rcases base with mP|rfl
  · obtain ⟨iw,y,f0⟩ := h.survivor u tk sg mP mj (c _ mP).2 fx.low yj lt eq
    have hi : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p k) v :=
      (not_frequently.mp (not_or.mp (pref i mP iw y j mj f0)).2).mono
        (fun _ n _ => not_lt.mp n)
    exact h.order_at u tk f0 (low_prefix split (fun _ m => (c _ m).1.2) iw y) hi low
  have inside : i ∈ I := closure_minimal tk.first tk.comp.isClosed mi
  have v1 : (M ∘ f) i = f i := h.freeze i inside bw.le yb
  have v2 : (M ∘ f) j = f j := h.move.lock (subset_closure mj)
  rw [v1,v2] at lt eq
  have f0 := Bond.of_lower u inside (tk.last mj) fb fx.low lt eq
  have no : ¬ Right (orients (!s) (level J K p k)) i :=
    fun r => mode (fun _ => ⟨r,j,a _ mj,f0⟩)
  have hi : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p k) v := by
    filter_upwards [after_cut no] with v g mv
    have b0 := g (c _ mv).1.1
    rwa [orients_not,Pi.neg_apply,neg_nonpos] at b0
  exact h.order_at u tk f0 ((eventually_mem_set.mpr (Iio_mem_nhds bw)).mono
    (fun _ e _ => le_of_lt e)) hi low

theorem FrozenStage.complete (h : FrozenStage J K p m M f I P Q F (δ/2) w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (sg : Signed m k) (a : ∀ j ∈ Q, j ∈ Ico L b ∧ front J K p j)
    (c : ∀ i ∈ P, i ∈ Ioc b R ∧ front J K p i)
    (endP : ClosingEdge f P Q b F)
    (bw : b < w) (yb : ordinate J K p b = k) (fb : front J K p b)
    (split : w = R ∨ ordinate J K p w ≠ k)
    (pref : PrefixSign J K p k w s P Q) (mode : ¬ HighCase J K p L b k s)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ j ∈ lowSet J K p k w P Q, f j ∉ F) :
    ∃ N, Cleared N f I P Q {y | Signed m y} F δ := by
  let T := lowSet J K p k w P Q
  have q := (tk.lower u).mapped M
  have sep (j) (mj : j ∈ T) : j ∉ closure P := by
    intro e
    have jb := (a _ mj.1).1.2
    rcases endP _ e with v|v|v
    · exact jb.asymm (c _ v).1.1
    · exact jb.ne v
    exact v.2 _ mj.1 rfl
  have g (j) (mj : j ∈ T) := q.below (sep j mj) (h.safe_low u tk sg
    (fun _ z => (a _ z).1) c endP bw yb fb split pref mode mj)
  have ok : groupSigns (M ∘ f) (reversedTests (M ∘ f) P Q) T := by
    intro U sub _
    have z := fun i (mi : i ∈ U) => g i (sub mi)
    cases s with
    | true => exact Or.inr z
    | false => exact Or.inl (by simpa [weight] using z)
  have out (j) (mj : j ∈ T) : j ∉ closure P ∧ (M ∘ f) j ∉ F :=
    ⟨sep j mj,by rw [h.move.lock (subset_closure mj.1)]; exact away _ mj⟩
  obtain ⟨N,v⟩ := q.low_motion (S := T) cf (half_pos pδ) (fun _ z => tk.last z.1) out ok
  refine ⟨_,h.move.then_low (Subset.refl _) v ?_⟩
  intro i mi j mj lt e y
  have f0 := Bond.of_lower u (tk.first mi) (tk.last mj) (c _ mi).2 (a _ mj).2 lt e
  have sg0 : Signed m (ordinate J K p i) := by
    change Signed m (f i).2.2 at y
    rw [u.fixed (tk.first mi)] at y
    exact y
  have mark : i ∈ marked J K p m P Q := ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,sg0⟩
  by_cases e0 : w < i ∨ ordinate J K p i ≠ k
  · exact Or.inl ⟨mark,e0⟩
  exact Or.inr ⟨mj,i,mi,le_of_not_gt (not_or.mp e0).1,not_not.mp (not_or.mp e0).2,f0⟩

end
end Tame.Level

end
