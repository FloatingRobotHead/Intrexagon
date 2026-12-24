module

public import Intrexagon.BrownSqueeze

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}
open WeakSakuma.Puncture

variable [ProperSpace V]

def north (V : Type*) [NormedAddCommGroup V] : Set (OnePoint V) :=
  OnePoint.some '' closedBall 0 1

def south (V : Type*) [NormedAddCommGroup V] : Set (OnePoint V) :=
  (OnePoint.some '' ball 0 1)ᶜ

theorem northClosed (V : Type*) [NormedAddCommGroup V] [ProperSpace V] :
    IsClosed (north V) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem southClosed (V : Type*) [NormedAddCommGroup V] :
    IsClosed (south V) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

theorem poles (V : Type*) [NormedAddCommGroup V] :
    north V ∪ south V = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases e : z ∈ OnePoint.some '' ball (0:V) 1
  · exact Or.inl (image_mono ball_subset_closedBall e)
  exact Or.inr e

theorem squeezeN (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] :
    Squeeze (↑(0:V) : OnePoint V) ∞ (north V) := by
  intro D d
  obtain ⟨ε,e,k⟩ := Metric.mem_nhds_iff.mp
    ((OnePoint.continuous_coe (X := V)).tendsto 0 d)
  let r := min (ε/2) (1/2)
  have p : 0 < r := lt_min (half_pos e) (by norm_num)
  have l : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have j : r < ε := (min_le_left _ _).trans_lt (half_lt_self e)
  let g := OnePoint.map (adjust r : V → V)
  have t : ∀ᶠ x in 𝓝 (∞ : OnePoint V), g x = x := by
    apply OnePoint.hasBasis_nhds_infty.mem_iff.mpr
    refine ⟨closedBall 0 2,⟨isClosed_closedBall,isCompact_closedBall _ _⟩,?_⟩
    rintro z (⟨y,m,rfl⟩|h)
    · rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at m
      exact congrArg OnePoint.some (adjust_eq (bend_far l m.le))
    rw [show z = ∞ from h]
    rfl
  have c : Continuous g := by
    apply (OnePoint.continuous_iff g).mpr
    exact ⟨(OnePoint.tendsto_coe_infty (X := V)).congr'
      ((OnePoint.tendsto_coe_infty (X := V)).eventually (t.mono fun _ h => h.symm)),
      OnePoint.continuous_coe.comp (adjust_cont p)⟩
  have q : Bijective g := (Equiv.ofBijective _ (adjust_bij (V := V) p l)).optionCongr.bijective
  have cc : Continuous (Equiv.ofBijective g q) := c
  refine ⟨cc.homeoOfEquivCompactToT2,?_,t,?_⟩
  · change ∀ᶠ x in 𝓝 (↑(0:V) : OnePoint V), g x = x
    rw [OnePoint.nhds_coe_eq,eventually_map]
    filter_upwards [ball_mem_nhds (0:V) (half_pos p)] with y m
    rw [mem_ball,dist_zero_right] at m
    exact congrArg OnePoint.some (adjust_eq (bend_small p m.le (norm_nonneg _)))
  rintro _ ⟨x,m,rfl⟩
  rw [mem_closedBall,dist_zero_right] at m
  apply k (a := adjust r x)
  rw [mem_ball,dist_zero_right,adjust_norm p l]
  exact ((bend_strict p l).monotone m).trans_lt ((bend_one l).trans_lt j)

theorem squeezeS (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] :
    Squeeze (∞ : OnePoint V) ↑(0:V) (south V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  let E := involution (0:V)
  have u : E ∞ = (↑(0:V) : OnePoint V) := rfl
  have w : E ↑(0:V) = ∞ := swap_self _
  intro D d
  have a : Tendsto E (𝓝 ∞) (𝓝 ↑(0:V)) := E.continuous.tendsto _
  have b : Tendsto E (𝓝 ↑(0:V)) (𝓝 ∞) := w ▸ E.continuous.tendsto ↑(0:V)
  have k : Tendsto E.symm (𝓝 ↑(0:V)) (𝓝 ∞) := by
    simpa only [← u,E.symm_apply_apply] using E.symm.continuous.tendsto (E ∞)
  obtain ⟨H,m,n,s⟩ := squeezeN V _ (k d)
  refine ⟨(E.trans H).trans E.symm,?_,?_,?_⟩
  · filter_upwards [a.eventually m] with z e
    simp only [Homeomorph.trans_apply,e,E.symm_apply_apply]
  · filter_upwards [b.eventually n] with z e
    simp only [Homeomorph.trans_apply,e,E.symm_apply_apply]
  intro z t
  apply s (x := E z)
  induction z using OnePoint.rec with
  | infty => exact mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  | coe z =>
    rw [south,mem_compl_iff,OnePoint.coe_injective.mem_set_image,mem_ball,dist_zero_right,not_lt] at t
    have ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le t)
    change swap (0:V) z ∈ OnePoint.some '' closedBall (0:V) 1
    rw [swap_of_ne ne,OnePoint.coe_injective.mem_set_image,mem_closedBall,dist_invAt,dist_zero_right]
    exact inv_le_one_of_one_le₀ t

end
end Tame.Brown

end
