module
public import Mesh
public import StarCells
public import Walk
public import FrontierCharts
public import ExteriorBoundary
public import Incidence
public import LocalCrossing
public import CorePL

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ}

abbrev SlopeSquare (F : Domain → R3) (m : ℤ) :=
  SquareFilling (slope F m) (F '' Tube)ᶜ

theorem square_model :
    ∃ e : StandardDisk ≃ₜ ↥slab, (∀ s, (e (diskBoundary s)).val = rim s) ∧
      ∀ z, ‖z.val‖ < 1 → ‖(e z).val‖ < 1 := by
  have eq : Metric.closedBall (0 : Plane) 1 = slab := by
    ext x; simp [slab,Metric.mem_closedBall]
  obtain ⟨e,h⟩ := Terminal.HalfSquare.square_disk
  let g := e.trans (Homeomorph.setCongr eq)
  have bg (s) : (g (diskBoundary s)).val = rim s := congrArg Subtype.val (h s)
  refine ⟨g,bg,fun z hz => ?_⟩
  have le : ‖(g z).val‖ ≤ 1 := (g z).property
  apply le.lt_of_ne
  intro he
  have pos : 0 < ‖(g z).val‖ := by linarith
  have same : diskBoundary (angle (g z).val pos) = z := by
    apply g.injective
    apply Subtype.ext
    rw [bg,rim_angle,he,inv_one,one_smul]
  rw [← same,diskBoundary,diskPoint_norm] at hz
  simp at hz

theorem SquareFilling.spans {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    Spans a U := by
  obtain ⟨e,bg,inside⟩ := square_model
  refine ⟨slab.restrict D.d ∘ e,D.embedding.comp e.isClosedEmbedding,fun s => ?_,
    fun z hz => D.inside _ (inside z hz)⟩
  exact (congrArg D.d (bg s)).trans (D.edge s)

end
end WeakSakuma
end
