module

public import PlaneSide
public import OpenPairsResolved
public import IntervalSquares

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
noncomputable section

theorem flat_of_inactive {K : Knot} {P : Set Space} {u : ℝ} (hp : IsClosed P)
    (on : K.curve u ∈ P) (off : K.curve u ∉ K.activeImage P) :
    u ∈ interior (K.curve ⁻¹' P) := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp] at off
  exact by_contra fun h => off ⟨on,h⟩

theorem cone_two_active {K : Knot} {t : Fin 6 → ℝ} {P : Set Space}
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (hp : P = {y | H y = d})
    (on : ∀ i, K.curve (t i) ∈ P) (sparse : SparseSix K t P) :
    Displacement.TwoActive
      (fun k => Displacement.upAt (fun s => H (K.curve s) - d) (t (modelToCyclic k)))
      (fun k => Displacement.downAt (fun s => H (K.curve s) - d) (t (modelToCyclic k))) := by
  obtain ⟨i,j,ne,cover⟩ := sparse
  refine ⟨i,j,ne,?_⟩
  intro k side
  apply cover k
  have zero : P = {y | H y - d = 0} := by simp only [hp, sub_eq_zero]
  have hz : H (K.curve (t (modelToCyclic k))) - d = 0 := by
    simpa only [zero, mem_ofPred_eq] using on (modelToCyclic k)
  change K.curve (t (modelToCyclic k)) ∈ K.activeImage P
  rw [zero]
  exact (K.curve_mem_activeImage_zero_iff (h := fun y => H y - d) hz).mpr side

end
end Tame.Ray.Box

end
