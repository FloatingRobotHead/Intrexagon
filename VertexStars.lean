module
public import Statement

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function StarGraph unitInterval
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X]
    (K : Tower.Complex V) (e : ↥K.points ≃ₜ X)

theorem star_open (i : V) : IsOpen {x : X | 0 < (e.symm x).val i} :=
  isOpen_lt continuous_const ((continuous_apply i).comp e.symm.continuous.subtype_val)

theorem star_exists (x : X) : ∃ i : V, x ∈ {y : X | 0 < (e.symm y).val i} := by
  by_contra h
  have nonpos (i : V) : (e.symm x).val i ≤ 0 := le_of_not_gt fun p => h ⟨i,p⟩
  have le := Finset.sum_nonpos (s := Finset.univ) (fun i _ => nonpos i)
  rw [K.total _ (e.symm x).property] at le
  exact one_pos.not_ge le

theorem star_preconnected (i : V) : IsPreconnected {x : X | 0 < (e.symm x).val i} := by
  apply e.symm.isInducing.isPreconnected_image.mp
  change IsPreconnected (e.symm '' (e.symm ⁻¹' {p : ↥K.points | 0 < p.val i}))
  rw [image_preimage_eq _ e.symm.surjective]
  exact region_preconnected i (fun _ h => h) fun _ x _ y _ m => (lt_min x y).trans_le (m i)

theorem star_cover [T2Space X] [ConnectedSpace X] (stop : ∀ p : ConnectedCover X, ¬ p.Two) :
    Terminal.CoversExact (fun i : V => {x : X | 0 < (e.symm x).val i}) :=
  BitCover.exact_on (fun Z => BitCover.has_section Z stop) id _ _ (K.star_open e)
    (K.star_exists e) (fun _ => Set.Subset.rfl) (K.star_preconnected e) (fun _ _ => id)

end
end WeakSakuma.Tower.Complex
end
