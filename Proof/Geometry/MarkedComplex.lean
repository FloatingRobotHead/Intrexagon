module
public import MarkedExterior
public import Arrangement
public import CellDimension

@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section

theorem Polygonal.hulls {M : Set R3} (poly : Polygonal M) : FiniteHulls M 2 := by
  obtain ⟨ι,inst,a,b,rfl⟩ := poly
  refine ⟨range (fun i => ({a i,b i} : Set R3)),finite_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨by simp,by simpa using ncard_insert_le (a i) {b i}⟩
  simp only [biUnion_range,convexHull_pair]

end
end WeakSakuma
end
