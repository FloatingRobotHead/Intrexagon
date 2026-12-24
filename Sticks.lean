module

public import Family

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Real Filter Topology
noncomputable section

variable (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
include A kn

theorem six_pieces {n : ℕ} (S : Fin n → Set Space) (cv : ∀ i, Convex ℝ (S i))
    (cov : range K.curve = ⋃ i, S i) : 6 ≤ n := by
  obtain ⟨H,s,_,x,h,sep⟩ := milnor_six A K kn
  choose f hf using fun i => mem_iUnion.mp (cov ▸ (h i).1 : x i ∈ ⋃ j, S j)
  have inj : Function.Injective f := by
    intro i j e
    apply sep
    apply connectedComponentIn_eq
    apply ((cv (f i)).inter (convex_hyperplane H.isLinear s)).isPreconnected.subset_connectedComponentIn
      ⟨hf i,(h i).2⟩
    · rw [cov]
      exact inter_subset_inter_left _ (subset_iUnion S (f i)) |>.trans (by rfl)
    exact ⟨e.symm ▸ hf j,(h j).2⟩
  simpa using Fintype.card_le_of_injective f inj

theorem six_sticks {n : ℕ} (p q : Fin n → Space)
    (cov : range K.curve = ⋃ i, segment ℝ (p i) (q i)) : 6 ≤ n :=
  six_pieces A K kn _ (fun _ => convex_segment _ _) cov

end
end Tame

end
