module
public import FaceChain
public import FaceBoundary
public import SimpleCycle
public import Triangulate

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

theorem Skeleton.boundary_count (S : Skeleton) (dis : S.Distinct)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    (upper : 3 * (S.f : ℤ) ≤ 2 * S.e) :
    2 * (S.e : ℤ) = 3 * S.f ∧
      ∀ i, (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card = 2 := by
  let d (i : Fin S.e) := ∑ t : Fin S.f, if i ∈ S.sidesOf t then (1:ℤ) else 0
  have deg (i : Fin S.e) (_ : i ∈ Finset.univ) : 2 ≤ d i := by
    obtain ⟨t,hi⟩ := faces i
    have pos : 0 < (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have parity := Nat.even_iff.mp (even i)
    rw [show d i = (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card from Finset.sum_boole _ _]
    omega
  have tri (t : Fin S.f) : (∑ i : Fin S.e, if i ∈ S.sidesOf t then (1:ℤ) else 0) = 3 := by
    obtain ⟨a,b,c⟩ := dis t
    have h : (S.sidesOf t).card = 3 :=
      Finset.card_eq_three.mpr ⟨_,_,_,a,b,c,rfl⟩
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,h]
    norm_num
  have total : ∑ i, d i = 3 * (S.f : ℤ) := by
    unfold d
    rw [Finset.sum_comm]
    simp_rw [tri]
    simp [mul_comm]
  have two : (∑ _i : Fin S.e, (2:ℤ)) = 2 * S.e := by simp [mul_comm]
  have eq := le_antisymm (Finset.sum_le_sum deg) (total.le.trans (upper.trans two.ge))
  refine ⟨two.symm.trans (eq.trans total),fun i => ?_⟩
  have step := (Finset.sum_eq_sum_iff_of_le deg).mp eq i (Finset.mem_univ _)
  unfold d at step
  rw [Finset.sum_boole] at step
  exact_mod_cast step.symm

end
end WeakSakuma.Terminal
end
