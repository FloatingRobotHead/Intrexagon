module
public import PlaneTest
public import CellDimension

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem dim (u : A.V → ℝ) (hu : u ∈ A.K.points) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ 4 := by
  apply A.rank_dim hu
  intro i _
  have n : Module.finrank ℝ R3 = 3 := by norm_num [R3]
  exact Nat.lt_succ_of_le ((A.tangent i).finrank_le.trans_eq n)

end
end WeakSakuma.FiniteCells
end
