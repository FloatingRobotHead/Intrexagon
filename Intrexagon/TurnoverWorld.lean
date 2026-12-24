module

public import Intrexagon.TurnoverRims

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x y z : R3} {r h a b k : ℝ}
open WeakSakuma.Puncture

theorem ring_border (m : (↑x : World) ∈ frontier (shell r)) (i : x ∈ ring r) :
    ‖x‖ = r ∨ ‖x‖ = r⁻¹ := by
  by_contra! n
  have p : r < ‖x‖ := lt_of_le_of_ne i.1 (Ne.symm n.1)
  have q : ‖x‖ < r⁻¹ := lt_of_le_of_ne i.2 n.2
  apply m.2
  apply mem_interior_iff_mem_nhds.mpr
  apply OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds
  filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds p),
    (continuous_norm.tendsto x).eventually (gt_mem_nhds q)] with y a b
  exact ⟨le_of_lt a,le_of_lt b⟩

theorem ambient (p : 0 < r) :
    ∃ E : World ≃ₜ World, E ↑(0:R3) = ∞ ∧ ∀ x ∈ ring r, E ↑x = ↑(reverse r x) := by
  classical
  let Q := (OnePoint.some : R3 → World)
  have h : Fit Q (ring r) (shell r) := Fit.inclusion OnePoint.continuous_coe.continuousOn
    OnePoint.coe_injective.injOn
  let F := Q ∘ reverse r ∘ invFunOn Q (ring r)
  have c : ContinuousOn F (shell r) := (OnePoint.continuous_coe.comp (rev_cont r)).comp_continuousOn
    (h.inverse (ring_compact r)).cont
  have a (x) (i : x ∈ ring r) : F ↑x = ↑(reverse r x) := by
    change Q (reverse r (invFunOn Q (ring r) (Q x))) = _
    rw [h.left i]
  have z := (h.compact (ring_compact r)).isClosed
  let J := involution (0:R3)
  let G := (shell r).piecewise F J
  have y (x) (i : x ∈ ring r) : G ↑x = ↑(reverse r x) :=
    (Set.piecewise_eq_of_mem _ _ _ (mem_image_of_mem Q i)).trans (a x i)
  have k : Continuous G := by
    rw [← continuousOn_univ]
    apply ContinuousOn.piecewise _ (c.mono (by rw [z.closure_eq]; exact inter_subset_right))
      J.continuous.continuousOn
    rintro x ⟨_,m⟩
    obtain ⟨v,i,rfl⟩ := frontier_subset_iff_isClosed.mpr z m
    change F ↑v = swap (0:R3) v
    rw [a _ i,swap_of_ne (norm_pos_iff.mp (p.trans_le i.1)),rim p i (ring_border m i)]
  have b : Involutive G := by
    intro x
    by_cases i : x ∈ shell r
    · obtain ⟨v,i,rfl⟩ := i
      rw [y _ i,y _ (reverse_mem p i),inv p i]
    have n : J x ∉ shell r := fun m =>
      i ((show J (J x) = x from swap_twice _ x) ▸ swap_ring p _ m)
    rw [show G x = J x from Set.piecewise_eq_of_notMem _ _ _ i,
      show G (J x) = J (J x) from Set.piecewise_eq_of_notMem _ _ _ n]
    exact swap_twice _ _
  let E : World ≃ₜ World := ⟨⟨G,G,b,b⟩,k,k⟩
  have m : (↑(0:R3):World) ∉ shell r := by
    rw [shell,OnePoint.coe_injective.mem_set_image]
    exact fun i => p.not_ge (by simpa using i.1)
  exact ⟨E,(Set.piecewise_eq_of_notMem _ F J m).trans (swap_self _),y⟩

end
end Tame.Turnover

end
