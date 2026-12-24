module
public import PieceFill
public import PieceSplit
public import PieceInduct
public import CellSingle
public import CellSeam
public import CellIntersection
public import CellJoin
public import StarChart

@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal Simplicial
open scoped Classical
noncomputable section

namespace Terminal.Numbered
variable {V X : Type} [TopologicalSpace X] [T2Space X] {U : V → Set X}
    (S : Numbered U) (mark : X → Set V)

omit [TopologicalSpace X] [T2Space X] in
theorem cells_union (L R : Finset (Fin S.sk.f)) : S.cells (L ∪ R) = S.cells L ∪ S.cells R := by
  ext s
  simp only [cells,Set.mem_setOf_eq,Set.mem_union,Finset.mem_union]
  grind

end Terminal.Numbered

namespace FlatLoop
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)

theorem line_trace (N : Numbered D.star) (em : IsClosedEmbedding γ) :
    range γ = D.mark ⁻¹' N.lines (D.curveEdges N.sk N.v) := by
  rw [D.edge_trace N.sk N.v N.nerve em]
  ext x
  simp only [mem_iUnion,mem_preimage,Numbered.lines,mem_setOf_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨D.mark_nonempty x,i,hi,fun v hv =>
      (N.ends i v).mpr (h v ((D.in_star_iff x v).mp hv))⟩
  rintro ⟨_,i,hi,h⟩
  exact ⟨i,hi,fun v hv => (N.ends i v).mp (h ((D.in_star_iff x v).mpr hv))⟩

end FlatLoop

end
end WeakSakuma
end
