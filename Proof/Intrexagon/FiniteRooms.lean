module

public import Intrexagon.Liftable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {ι : Type*} {S : ι → Set Strip} {M : ι → Strip ≃ₜ Strip}

theorem place_on (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (off : ∀ i x, x ∉ S i → M i x = x) (ap : ∀ i, PL.Made (M i))
    {I : Set ι} (fin : I.Finite) :
    ∃ G : Strip ≃ₜ Strip, PL.Made G ∧
      (∀ i ∈ I, ∀ x ∈ S i, G x = M i x) ∧
      (∀ x, (∀ i ∈ I, x ∉ S i) → G x = x) := by
  classical
  induction I, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun _ h => (notMem_empty _ h).elim,fun _ _ => rfl⟩
  | @insert i I fresh _ ih =>
    obtain ⟨G,g,on,fix⟩ := ih
    refine ⟨G.trans (M i),g.trans (ap _),?_,?_⟩
    · rintro j (rfl|h) x m
      · rw [Homeomorph.trans_apply,fix x (fun k a t =>
          disjoint_left.mp (dis (show j ≠ k from fun e => fresh (e ▸ a))) m t)]
      rw [Homeomorph.trans_apply,on j h _ m]
      exact off _ _ (disjoint_left.mp (dis (show j ≠ i from fun e => fresh (e ▸ h)))
        (region_preserved (off j) m))
    intro x n
    rw [Homeomorph.trans_apply,fix _ (fun j a => n j (Or.inr a)),off _ _ (n i (mem_insert _ _))]

theorem place [Finite ι] (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (off : ∀ i x, x ∉ S i → M i x = x) (ap : ∀ i, PL.Made (M i)) :
    ∃ G : Strip ≃ₜ Strip, PL.Made G ∧
      (∀ i, ∀ x ∈ S i, G x = M i x) ∧
      (∀ x, (∀ i, x ∉ S i) → G x = x) := by
  simpa using place_on dis off ap (Set.finite_univ : (Set.univ : Set ι).Finite)

end
end Tame.Clear

end
