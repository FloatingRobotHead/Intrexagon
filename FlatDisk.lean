module
public import SheetLift
public import FlatTests
public import Saturate
public import RegularDisk
public import CommonCells

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function
noncomputable section

theorem disk_cells {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : StandardDisk → E} (ed : IsEmbedding d)
    (pl : FlatCover (range d) 2) (bd : FlatCover (range (d ∘ diskBoundary)) 1) :
    ∃ (I : Type) (_ : Fintype I) (A : FiniteCells E I), A.region = range d := by
  obtain ⟨P,fp,dp,cp⟩ := pl
  obtain ⟨L,fl,dl,cl⟩ := bd
  obtain ⟨dense,op⟩ := disk_regular ed fp fl dp dl cp cl
  obtain ⟨I,inst,test,tests⟩ := flat_tests fp fl
  have cm := isCompact_range ed.continuous
  exact ⟨I,inst,⟨test,range d,cm,saturated_of_regular cm.isClosed dense op tests⟩,rfl⟩

theorem flat_disk {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (planes : FlatCover (range f) 2) (lines : FlatCover (range (f ∘ diskBoundary)) 1) :
    Nonempty (TriangleMap f) := by
  obtain ⟨J,inst,g,ed,pl,bd⟩ := lift_flat cf loc planes lines
  obtain ⟨I,_,A,reg⟩ := disk_cells ed pl bd
  obtain ⟨e,eq⟩ := A.parametrization ed reg
  refine ⟨⟨A.V,A.K,A.flat_dim (k := 2) (reg.symm ▸ pl),e.symm,fun i => (A.center i).1,?_⟩⟩
  intro x
  have h := congrArg (LinearMap.fst ℝ R3 (J → ℝ)) (eq (e.symm x))
  rw [e.apply_symm_apply,FiniteCells.point,map_sum] at h
  simp only [map_smul] at h
  exact h

end
end WeakSakuma.Position
end
