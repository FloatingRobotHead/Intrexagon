module

public import Intrexagon.JoinedMoves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a i k x y L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}

def ClearLevel (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (I P Q : Set ℝ) (k : ℝ) :=
  ∀ M, Retains M k → ∀ V : Set ℝ, IsClosed V → k ∉ V → ∀ δ > 0,
    ∃ N, Cleanup m N (M ∘ Chord.image J K p) I P Q {k} (planes V) δ

def CanOmit (f : ℝ → Strip) (I P Q V : Set ℝ) :=
  ∀ δ > 0, ∃ M, Cleared M f I P Q Vᶜ (planes V) δ

theorem CanOmit.erase (u : CanOmit (Chord.image J K p) I P Q (insert k V))
    (cv : IsClosed V) (n : k ∉ V) (v : ClearLevel J K p .straight I P Q k) :
    CanOmit (Chord.image J K p) I P Q V := by
  intro δ pos
  obtain ⟨M,q⟩ := u (δ/2) (half_pos pos)
  have e : Retains M k := retains_of_small q.short fun _ h => q.fixed (Or.inl h)
  obtain ⟨N,g⟩ := v M e V cv n (δ/2) (half_pos pos)
  have sub : planes V ⊆ planes (insert k V) := fun _ h => Or.inr h
  have un : Vᶜ ⊆ (insert k V)ᶜ ∪ {k} := by
    intro x hx
    by_cases p : x = k
    · exact .inr p
    exact .inl (not_or.mpr ⟨p,hx⟩)
  refine ⟨M.trans N,(Cleanup.join (Cleanup.straight q) g sub un
    (compl_subset_compl.mpr (subset_insert k V)) (singleton_subset_iff.mpr n)).toCleared⟩

theorem CanOmit.finish (u : CanOmit (Chord.image J K p) I P Q V) (fin : V.Finite)
    (rule : ∀ k ∈ V, ClearLevel J K p .straight I P Q k) :
    ClearsSigned J K p .straight (Chord.image J K p) I P Q ∅ := by
  induction V,fin using Set.Finite.induction_on with
  | empty =>
    intro δ pos
    obtain ⟨M,g⟩ := u δ pos
    have e : (∅ : Set ℝ)ᶜ = {y | Signed .straight y} := by ext; simp [Signed]
    exact ⟨M,((Cleanup.straight g).narrow e (empty_subset _)).raw⟩
  | @insert k V n fin ih =>
    exact ih (u.erase fin.isClosed n (rule _ (.inl rfl))) fun i a => rule i (.inr a)

theorem ClearLevel.plane (v : ClearLevel J K p .plane I P Q 0) :
    ClearsSigned J K p .plane (Chord.image J K p) I P Q ∅ := by
  intro δ pos
  obtain ⟨M,g⟩ := v (Homeomorph.refl Strip) ⟨fun _ _ => rfl,fun _ e => e,fun _ e => e⟩
    ∅ isClosed_empty (notMem_empty _) δ pos
  have e : ({0} : Set ℝ) = {y | Signed .plane y} := by ext; simp [Signed]
  change Cleanup .plane M (Chord.image J K p) I P Q {0} (planes ∅) δ at g
  exact ⟨M,(g.narrow e (empty_subset _)).raw⟩

def MiddleLevel (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R k : ℝ) :=
  ClearLevel J K p m (Icc L R) (Ioo l r) (wings L l r R) k

def cutLevels (J : Camera) (K : Knot) (p l r : ℝ) : Set ℝ :=
  {0,ordinate J K p l,ordinate J K p r}

theorem ShortFrame.by_levels (q : ShortFrame J K p m L a l t r R)
    (each : ∀ k ∈ cutLevels J K p l r, Signed m k → MiddleLevel J K p m L l r R k) :
    SignedMiddle J K p m L l r R := by
  cases m
  · exact CanOmit.finish (V := cutLevels J K p l r) (fun _ pos => q.off_cuts rfl pos)
      (((finite_singleton _).insert _).insert _) fun k mk => each k mk (.inr rfl)
  exact ClearLevel.plane (each 0 (.inl rfl) (.inl rfl))

end
end Tame.Level

end
