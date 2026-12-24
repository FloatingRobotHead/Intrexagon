module
public import MeshSigns

@[expose] public section
namespace WeakSakuma.FiniteCells
noncomputable section
variable {J : Type} [Fintype J]

theorem map_realize {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : FiniteCells X J) (L : X →ₗ[ℝ] R3) (x : ↥A.K.points) :
    L (A.realize x) = Position.affine (L ∘ A.center) x := by
  simp only [realize,Function.comp_apply,point,map_sum,map_smul,Position.affine]

theorem linear_refine {V : Type} [Fintype V] (A : FiniteCells (V → ℝ) J)
    (v : V → R3) (x : ↥A.K.points) :
    ∑ i, A.realize x i • v i =
      Position.affine (fun j => ∑ i, A.center j i • v i) x := by
  let L : (V → ℝ) →ₗ[ℝ] R3 := ∑ i, (LinearMap.proj i).smulRight (v i)
  simpa only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Function.comp_def] using A.map_realize L x

end
end WeakSakuma.FiniteCells
end
