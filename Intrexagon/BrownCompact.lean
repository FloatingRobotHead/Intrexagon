module

public import Intrexagon.BrownColumn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure DoubleMap (f : X → Y) (a b : Y) : Prop where
  cont : Continuous f
  onto : Surjective f
  single : ∀ z, z ≠ a → z ≠ b → Simple f z

structure Resolved (q f : X → Y) (a : Y) : Prop where
  cont : Continuous q
  onto : Surjective q
  single : ∀ z, z ≠ a → Simple q z
  near : ∀ᶠ y in 𝓝 a, ∀ x, q x = y ↔ f x = y

theorem DoubleMap.swap {f : X → Y} {a b : Y} (d : DoubleMap f a b) :
    DoubleMap f b a := ⟨d.cont,d.onto,fun z u v => d.single z v u⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  {F : OnePoint V → OnePoint V} {a b : V}

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem DoubleMap.cut (m : DoubleMap F ↑a ↑b) (id : ∀ᶠ x in 𝓝 ∞, F x = x) :
    ∃ (f : V → V) (r : ℝ), Pinch f a b r ∧ F = OnePoint.map f := by
  have top := id.self_of_nhds
  have ne (x : V) : (F x) ≠ ∞ := fun e => OnePoint.coe_ne_infty x
    (m.single _ (OnePoint.infty_ne_coe a) (OnePoint.infty_ne_coe b) _ _ e top)
  choose f val using fun x => OnePoint.ne_infty_iff_exists.mp (ne x)
  have c : Continuous f := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    ((m.cont.comp OnePoint.continuous_coe).congr fun x => (val x).symm)
  have s : Surjective f := by
    intro y
    obtain ⟨x,e⟩ := m.onto y
    induction x using OnePoint.rec with
    | infty => exact (OnePoint.infty_ne_coe y (top.symm.trans e)).elim
    | coe x => exact ⟨x,OnePoint.coe_injective ((val x).trans e)⟩
  have i (z) (u : z ≠ a) (w : z ≠ b) : Simple f z := by
    intro x y g k
    apply OnePoint.coe_injective
    exact m.single (z : OnePoint V) (mt (fun h => OnePoint.coe_injective h) u) (mt (fun h => OnePoint.coe_injective h) w)
      _ _ ((val x).symm.trans (congrArg OnePoint.some g))
      ((val y).symm.trans (congrArg OnePoint.some k))
  have t := (OnePoint.tendsto_coe_infty (X := V)).eventually id
  rw [coclosedCompact_eq_cocompact] at t
  obtain ⟨K,k,out⟩ := mem_cocompact.mp t
  obtain ⟨d,h⟩ := (isBounded_iff_subset_closedBall (0:V)).mp k.isBounded
  obtain ⟨r,rd,ra,rb⟩ : ∃ r : ℝ, d < r ∧ ‖a‖ < r ∧ ‖b‖ < r :=
    ⟨max d (max ‖a‖ ‖b‖) + 1,by grind,by grind,by grind⟩
  refine ⟨f,r,⟨c,s,ra,rb,i,?_⟩,?_⟩
  · intro x e
    have n : x ∉ K := fun j => (rd.trans_le e).not_ge (by simpa using h j)
    exact OnePoint.coe_injective ((val x).trans (out n))
  ext x
  induction x using OnePoint.rec with
  | infty => exact top
  | coe x => exact (val x).symm

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem Collapse.extend {q f : V → V} (p : Collapse q f a) :
    Resolved (OnePoint.map q) (OnePoint.map f) ↑a := by
  refine ⟨OnePoint.continuous_map p.proper.continuous ?_,?_,?_,?_⟩
  · rw [coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp p.proper).2
  · intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨∞,rfl⟩
    | coe y =>
      obtain ⟨x,rfl⟩ := p.onto y
      exact ⟨x,rfl⟩
  · intro z e x y l r
    subst z
    induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
      simp only [OnePoint.map_infty,OnePoint.map_some,OnePoint.coe_eq_coe,
        ne_eq,OnePoint.coe_ne_infty,OnePoint.infty_ne_coe,not_false_eq_true] at e r ⊢
    exact p.single _ e _ _ rfl r
  rw [OnePoint.nhds_coe_eq,eventually_map]
  filter_upwards [p.near] with y h x
  induction x using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe x => simp only [OnePoint.map_some,OnePoint.coe_eq_coe,h x]

theorem DoubleMap.affine (m : DoubleMap F ↑a ↑b) (id : ∀ᶠ x in 𝓝 ∞, F x = x)
    (dim : 1 < Module.finrank ℝ V) (n : a ≠ b) : ∃ q, Resolved q F ↑a := by
  obtain ⟨f,r,p,e⟩ := m.cut id
  obtain ⟨q,u⟩ := p.collapse dim n
  rw [e]
  exact ⟨_,u.extend⟩

end
end Tame.Brown

end
