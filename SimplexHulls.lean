module
public import TerminalCells

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set StarGraph
noncomputable section

theorem hulls {V : Type} [Fintype V] (K : Tower.Complex V) {k : ℕ}
    (dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ k) :
    FiniteHulls K.points k := by
  classical
  let supports := (fun x : V → ℝ => {i | x i ≠ 0}) '' K.points
  refine finite_hulls (C := supports) (s := fun s => vertex '' s) (toFinite _) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(toFinite _).image vertex,(ncard_image_le (toFinite _)).trans (dim x hx)⟩
  have hull (x : V → ℝ) (hx : x ∈ K.points) :
      ∃ v, convexHull ℝ (vertex '' {i | x i ≠ 0}) = truncated v 0 {i | x i ≠ 0} := by
    obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((K.total _ hx).trans_ne one_ne_zero)
    have eq : corner v 0 = vertex := by funext i j; simp [vertex,corner]
    exact ⟨v,by rw [truncated_hull _ _ _ le_rfl zero_lt_one hv,eq]⟩
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨v,e⟩ := hull x hx
    refine mem_iUnion₂.mpr ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [e]
    exact ⟨K.nonneg x hx,K.total x hx,fun _ h => not_not.mp h,K.nonneg x hx v⟩
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := mem_iUnion₂.mp hy
  obtain ⟨v,e⟩ := hull x hx
  rw [e] at mem
  exact K.face x hx y mem.1 mem.2.1 fun j h => mem.2.2.1 j fun n => n h

end
end WeakSakuma.Tower.Complex
end
