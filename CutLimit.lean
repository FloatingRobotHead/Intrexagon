module

public import SliceCoordinates
public import ArcLate
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology
variable {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
  {w g Y Z T : ℝ} {ι : Type*} {F : Filter ι} {y z t r : ι → ℝ}

theorem cut_limit (cH : Continuous H) (cy : Tendsto y F (𝓝 Y))
    (cz : Tendsto z F (𝓝 Z)) (ct : Tendsto t F (𝓝 T))
    (cr : Tendsto r F (𝓝 0))
    (straddle : T*(Z-0*Y) ∈ uIoo (cutForm L X Y Z T 0 (H w-P)) (cutForm L X Y Z T 0 (H g-P)))
    (below : ∀ f ∈ uIcc w g, cutForm L X Y Z T 0 (H f-P) = T*(Z-0*Y) → L (H f-P) < Y) :
    ∀ᶠ n in F, ∃ f ∈ uIcc w g,
      cutForm L X (y n) (z n) (t n) (r n) (H f-P) = t n*(z n-r n*y n) ∧ L (H f-P) < y n := by
  have level := ct.mul (cz.sub (cr.mul cy))
  have cut (f : ℝ) : Tendsto
      (fun n => cutForm L X (y n) (z n) (t n) (r n) (H f-P)) F
      (𝓝 (cutForm L X Y Z T 0 (H f-P))) :=
    ((ct.sub cy).mul_const _).sub (((cr.mul ct).sub cz).mul_const _)
  have inside : ∀ᶠ n in F, t n*(z n-r n*y n) ∈
      uIoo (cutForm L X (y n) (z n) (t n) (r n) (H w-P))
        (cutForm L X (y n) (z n) (t n) (r n) (H g-P)) := by
    rw [uIoo_eq_union] at straddle
    rcases straddle with ⟨l,h⟩|⟨l,h⟩
    · exact (((cut w).eventually_lt level l).and (level.eventually_lt (cut g) h)).mono
        fun _ p => mem_uIoo_of_lt p.1 p.2
    exact (((cut g).eventually_lt level l).and (level.eventually_lt (cut w) h)).mono
      fun _ p => mem_uIoo_of_gt p.1 p.2
  have bound : ∀ᶠ n in F, ∀ f ∈ uIcc w g, cutForm L X (y n) (z n) (t n) (r n) (H f-P) =
      t n*(z n-r n*y n) → L (H f-P) < y n := by
    apply Arc.eventually_on_uIcc tendsto_const_nhds tendsto_const_nhds
    intro f hf
    have ch : Tendsto (fun p : ι × ℝ => H p.2 - P) (F ×ˢ 𝓝 f) (𝓝 (H f-P)) :=
      ((cH.tendsto f).comp tendsto_snd).sub_const _
    have cl := (L.continuous_of_finiteDimensional.tendsto _).comp ch
    by_cases eq : cutForm L X Y Z T 0 (H f-P) = T*(Z-0*Y)
    · exact (cl.eventually_lt (cy.comp tendsto_fst) (below f hf eq)).mono fun _ h _ => h
    have cx := (X.continuous_of_finiteDimensional.tendsto _).comp ch
    have both := ((((ct.sub cy).comp tendsto_fst).mul cx).sub
      ((((cr.mul ct).sub cz).comp tendsto_fst).mul cl)).sub (level.comp tendsto_fst)
    exact (both.eventually_ne (sub_ne_zero.mpr eq)).mono fun _ h he => (h (sub_eq_zero.mpr he)).elim
  filter_upwards [inside,bound] with n cross good
  let D := cutForm L X (y n) (z n) (t n) (r n)
  have c : Continuous (fun f => D (H f-P)) :=
    D.continuous_of_finiteDimensional.comp (cH.sub continuous_const)
  obtain ⟨f,hf,e⟩ := intermediate_value_uIcc (a := w) (b := g) c.continuousOn (uIoo_subset_uIcc_self cross)
  exact ⟨f,hf,e,good f hf e⟩

end Tame.Triangle

end
