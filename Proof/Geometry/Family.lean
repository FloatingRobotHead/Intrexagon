module

public import Bridge
public import Milnor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Real Filter Topology
noncomputable section

variable (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
include A kn

theorem open_six :
    ∃ U : Set ((Space →L[ℝ] ℝ) × ℝ), IsOpen U ∧ U.Nonempty ∧
      ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ p ∈ U,
        Zigzag (K.curve ∘ t) p.1.toLinearMap p.2 ∧ SixAt K p.1.toLinearMap p.2 ∧
        3 ≤ peakComponents K p.1.toLinearMap := by
  obtain ⟨t,o,m,tr⟩ := A K kn
  obtain ⟨H,s,alt⟩ := steep tr
  let U : Set ((Space →L[ℝ] ℝ) × ℝ) := {p | Zigzag (K.curve ∘ t) p.1.toLinearMap p.2}
  refine ⟨U,?_,⟨(LinearMap.toContinuousLinearMap H,s),alt⟩,t,o,m,tr,fun p hp =>
    ⟨hp,six_at K t o m hp,three_peaks o m hp⟩⟩
  have ev (i : Fin 6) : Continuous (fun p : (Space →L[ℝ] ℝ) × ℝ => p.1 ((K.curve ∘ t) i)) :=
    continuous_fst.clm_apply continuous_const
  unfold U Zigzag
  simp only [Set.ofPred_and]
  exact (isOpen_lt continuous_snd (ev 0)).inter ((isOpen_lt (ev 1) continuous_snd).inter
    ((isOpen_lt continuous_snd (ev 2)).inter ((isOpen_lt (ev 3) continuous_snd).inter
    ((isOpen_lt continuous_snd (ev 4)).inter (isOpen_lt (ev 5) continuous_snd)))))

end

theorem milnor_six (A : IntrexagonTheorem) (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) : SixSections K := by
  obtain ⟨_,_,⟨p,hp⟩,_,_,_,_,all⟩ := open_six A K kn
  exact ⟨_,_,(all p hp).2.1⟩
end Tame

end
