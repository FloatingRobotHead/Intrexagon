module

public import ArcSample
public import AxisContact
public import DeviationSlice
public import SweepTripleAlgebra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology Ray.Box.ScaleArray.Sweep

theorem station_limits {K : Knot} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {ι : Type*} {F : Filter ι} {v : ι → ℝ} {V : ℝ} (cv : Tendsto v F (𝓝 V))
    (zero : X (K.curve V-P) = 0) (pos : 0 < L (K.curve V-P)) :
    Tendsto (fun i => L (K.curve (v i)-P)) F (𝓝 (L (K.curve V-P))) ∧
    Tendsto (fun i => slope L X P (K.curve (v i))) F (𝓝 0) := by
  have diff := ((K.continuous.tendsto V).comp cv).sub_const P
  have long := (L.continuous_of_finiteDimensional.tendsto _).comp diff
  refine ⟨long,?_⟩
  simpa only [Function.comp_apply,zero,zero_div] using!
    ((X.continuous_of_finiteDimensional.tendsto _).comp diff).div long pos.ne'

theorem AxisContact.deviation_point {K : Knot} {H L X : Space →ₗ[ℝ] ℝ}
    {P : Space} {d w g e Q G : ℝ} {ι : Type*} {F : Filter ι} {a b p : ι → ℝ}
    (axis : AxisContact K.curve L X P w g 0)
    (hp : ∀ i, K.curve (p i) = P)
    (aq : X (K.curve Q-P) = 0) (ag : X (K.curve G-P) = 0)
    (hv : 0 < L (K.curve Q-P)) (ht : L (K.curve Q-P) < L (K.curve G-P))
    (ca : Tendsto a F (𝓝 Q)) (cb : Tendsto b F (𝓝 G)) :
    ∀ᶠ i in F, 0 < (slope L X P (K.curve (a i)) - slope L X P (K.curve (b i))) * X (K.curve e-P) →
      ∃ f ∈ uIcc w g,
        SignedFive K H d ![e,a i,f,b i,p i] → Minor.HasCertificate K := by
  obtain ⟨cv,cq⟩ := station_limits ca aq hv
  obtain ⟨ct,cr⟩ := station_limits cb ag (hv.trans ht)
  by_cases hx : X (K.curve e-P) = 0
  · simp [hx]
  have tiny : ∀ᶠ u in 𝓝[>] (0:ℝ), u * L (K.curve e-P) < L (K.curve Q-P) :=
    ((continuous_id.mul continuous_const).tendsto (0:ℝ)).eventually_lt_const
      (by simpa using hv) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨u,lo,hu,cuts⟩ := (tiny.and
    (axis.deviation K.continuous (hv.trans ht) (L (K.curve e-P)) (X (K.curve e-P)) ct cr)).exists
  filter_upwards [fixed_deviation_slice hv ht hx cv ct cq cr hu.1 lo,cuts] with i ready hit side
  obtain ⟨hy,hv',ht',hs⟩ := ready side
  obtain ⟨f,hf,cut⟩ := hit
  refine ⟨f,hf,fun sg => ?_⟩
  exact sg.trefoil (L := L) (X := X) (hp i) hu rfl rfl cut hy hv' ht' hs

end Tame.Triangle

end
