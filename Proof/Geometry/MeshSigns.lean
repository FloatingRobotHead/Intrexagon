module
public import TerminalCells

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set
noncomputable section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {J : Type} [Fintype J] (A : FiniteCells X J)

theorem vertex_label (x : ↥A.K.points) (i : A.V) (hi : x.val i ≠ 0) :
    A.label (A.realize x) ⊆ A.label (A.center i) := by
  obtain ⟨j,_,eq,small⟩ := A.point_label (u := x.val) x.property
  change A.label (A.point x.val) ⊆ _
  rw [eq,A.center_label]
  exact small i hi

theorem vertex_sign (x : ↥A.K.points) (i : A.V) (hi : x.val i ≠ 0)
    (p : AffineTest X) (hp : p ∈ Set.range A.test) (hx : 0 ≤ p.eval (A.realize x)) :
    0 ≤ p.eval (A.center i) := by
  obtain ⟨j,rfl⟩ := hp
  exact (A.sub_iff.mp (A.vertex_label x i hi)).1 j hx

end
end WeakSakuma.FiniteCells
end
