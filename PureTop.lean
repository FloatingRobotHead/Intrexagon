module
public import InteriorLines
public import TetraStar

@[expose] public section
namespace WeakSakuma
open Set Topology Filter Radial Tower
noncomputable section

theorem line_through_pair {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (v : V → E) (u : V → ℝ)
    (total : ∑ i, u i = 1) {a b : V} (sub : {i | u i ≠ 0} ⊆ {a,b}) :
    ∑ i, u i • v i = v a + u b • (v b - v a) := by
  have diff : (∑ i, u i • v i) - v a = ∑ i, u i • (v i - v a) := by
    simp [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total]
  rw [add_comm,← sub_eq_iff_eq_add,diff]
  apply Finset.sum_eq_single b
  · intro i _ ne
    by_cases e : u i = 0
    · simp [e]
    have eq : i = a := (show i = a ∨ i = b from sub e).resolve_right ne
    simp [eq]
  simp

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  {H : P.Rise f} (D : H.Triangulation)

theorem support_eq (x : H.B.X) : {i | x ∈ D.star i} = {i | (D.e.symm x).val i ≠ 0} :=
  Set.ext (D.in_star_iff x)

theorem grows {x y : H.B.X} (hx : x ∈ H.interiorSetᶜ) (hy : y ∈ H.interiorSet) :
    ∃ i, x ∉ D.star i ∧ y ∈ D.star i := by
  obtain ⟨B,bd⟩ := D.boundary
  obtain ⟨i,hi,off⟩ := not_subset.mp (mt (D.mark_bd bd y).mpr (not_not.mpr hy))
  exact ⟨i,fun m => off ((D.mark_bd bd x).mp hx m),hi⟩

theorem boundary_size (charts : HasBoundaryCharts H.interiorSetᶜ)
    {x : H.B.X} (hx : x ∈ H.interiorSetᶜ) : {i | x ∈ D.star i}.ncard ≤ 3 := by
  obtain ⟨y,keep,hy⟩ := H.interior_near charts (D.stars_near x)
  obtain ⟨i,miss,hit⟩ := D.grows hx hy
  have lt : {i | x ∈ D.star i} ⊂ {i | y ∈ D.star i} :=
    ⟨fun ⦃k⦄ => keep k,fun sub => miss (sub hit)⟩
  have full := D.dim (D.e.symm y)
  rw [← D.support_eq y] at full
  exact Nat.le_of_lt_succ ((ncard_lt_ncard lt).trans_le full)

theorem edge_pair (x : H.B.X) (le : {i | x ∈ D.star i}.ncard ≤ 2) :
    ∃ a b, {i | x ∈ D.star i} ⊆ {a,b} := by
  have pos : 0 < {i | x ∈ D.star i}.ncard :=
    (ncard_pos (toFinite _)).mpr (D.K.star_exists D.e x)
  rcases show {i | x ∈ D.star i}.ncard = 1 ∨ {i | x ∈ D.star i}.ncard = 2 from by omega with h|h
  · obtain ⟨a,e⟩ := ncard_eq_one.mp h
    exact ⟨a,a,by simp [e]⟩
  obtain ⟨a,b,_,e⟩ := ncard_eq_two.mp h
  exact ⟨a,b,e.subset⟩

theorem off_edges {v : D.V → R3}
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    {x : H.B.X} (off : ¬ ∃ p : D.V × D.V, ∃ t : ℝ,
      P.e (H.r.q x) = v p.1 + t • (v p.2 - v p.1)) : 3 ≤ {i | x ∈ D.star i}.ncard := by
  by_contra! lt
  obtain ⟨i,j,sub⟩ := D.edge_pair x (Nat.le_of_lt_succ lt)
  rw [D.support_eq] at sub
  have eq := aff (D.e.symm x)
  rw [D.e.apply_symm_apply] at eq
  exact off ⟨(i,j),_,eq.trans (line_through_pair v _ (D.K.total _ (D.e.symm x).property) sub)⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
