module

public import Intrexagon.LayerFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {ι : Type} {S : ι → Set Strip} {M : ι → Strip ≃ₜ Strip}

theorem countable_place [Countable ι] (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (off : ∀ i x, x ∉ S i → M i x = x) (ap : ∀ i, PL.Made (M i))
    (tail : ∀ ε > 0, ∀ᶠ i in cofinite, Stack.Small (M i) ε) :
    ∃ G : Strip ≃ₜ Strip, PL.Made G ∧
      (∀ i, ∀ x ∈ S i, G x = M i x) ∧
      (∀ x, (∀ i, x ∉ S i) → G x = x) := by
  obtain ⟨e,h⟩ := Countable.exists_injective_nat ι
  let A := Function.extend e S (fun _ => ∅)
  let H := Function.extend e M (fun _ => Homeomorph.refl Strip)
  have y (i) : A (e i) = S i := h.extend_apply _ _ _
  have z (i) : H (e i) = M i := h.extend_apply _ _ _
  have a {n} (m : n ∉ range e) : A n = ∅ := Function.extend_apply' _ _ n m
  have b {n} (m : n ∉ range e) : H n = Homeomorph.refl Strip := Function.extend_apply' _ _ n m
  have sep : Separate A H := by
    constructor
    · intro n m ne
      change Disjoint (A n) (A m)
      by_cases p : n ∈ range e
      · by_cases q : m ∈ range e
        · obtain ⟨i,rfl⟩ := p
          obtain ⟨j,rfl⟩ := q
          rw [y,y]
          exact dis (fun w => ne (congrArg _ w))
        rw [a q]
        exact disjoint_empty _
      rw [a p]
      exact empty_disjoint _
    · intro n x m
      by_cases r : n ∈ range e
      · obtain ⟨i,rfl⟩ := r
        rw [z]
        exact off i x (by rwa [y] at m)
      rw [b r]; rfl
    intro ε p
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [((eventually_cofinite.mp (tail ε p)).image e).eventually_cofinite_notMem]
      with n m
    by_cases r : n ∈ range e
    · obtain ⟨i,rfl⟩ := r
      rw [z]
      exact not_not.mp fun v => m ⟨i,v,rfl⟩
    rw [b r]
    exact fun _ => (dist_self _).trans_lt p
  have ah (n) : PL.Made (H n) := by
    by_cases r : n ∈ range e
    · obtain ⟨i,rfl⟩ := r
      rw [z]; exact ap i
    rw [b r]
    exact (PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made
  obtain ⟨G,g,on,fix⟩ := sep.assemble ah
  refine ⟨G,g,fun i x m => ?_,fun x m => fix x ?_⟩
  · rw [on (e i) x (by rwa [y]),z]
  intro n
  by_cases r : n ∈ range e
  · obtain ⟨i,rfl⟩ := r
    rw [y]; exact m i
  rw [a r]; exact notMem_empty _

end
end Tame.Clear

end
