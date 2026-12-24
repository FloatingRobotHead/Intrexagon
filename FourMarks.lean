module

public import Ball

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Real Filter Topology
noncomputable section

open Hull
lemma count_samples {n : ℕ} {K : Knot} {S : Set Space} (x : Fin n → ℝ)
    (mem : ∀ i, K.curve (x i) ∈ S)
    (ord : ∀ i j, i < j → x i < x j ∧ x j < x i + 1) : (n : ENat) ≤ S.encard := by
  have diff (i j) (lt : i < j) : K.curve (x i) ≠ K.curve (x j) := by
    obtain ⟨a,b⟩ := ord i j lt
    have per (t : ℝ) (z : ℤ) : K.curve (t-z) = K.curve t := by
      simpa using K.periodic.sub_int_mul_eq (x:=t) z
    have l := Int.floor_le (x i)
    have u := Int.lt_floor_add_one (x i)
    intro eq
    rcases lt_or_ge (x j - ⌊x i⌋) 1 with h|h
    · have e := K.embedded (x₁:=x i-⌊x i⌋) (x₂:=x j-⌊x i⌋)
        ⟨by linarith,by linarith⟩ ⟨by linarith,h⟩ (by rw [per,per,eq])
      linarith
    have e := K.embedded (x₁:=x i-⌊x i⌋) (x₂:=x j-⌊x i⌋-1)
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by rw [K.periodic.sub_eq,per,per,eq])
    linarith
  have inj : Function.Injective (K.curve ∘ x) := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => diff j i h eq.symm) (le_of_not_gt fun h => diff i j h eq)
  simpa [encard_univ,ENat.card_eq_coe_fintype_card] using
    encard_le_encard_of_injOn (show MapsTo (K.curve ∘ x) univ S from fun i _ => mem i) inj.injOn

lemma strict_four (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
    (H : Form) (ne : H ≠ 0) (B : Set ℝ) (fin : B.Finite) :
    ∃ a b c d r : ℝ, r ∉ B ∧ a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
      H (K.curve a) < r ∧ r < H (K.curve b) ∧ H (K.curve c) < r ∧ r < H (K.curve d) := by
  obtain ⟨t,x,_,ord,m,_,p,h⟩ := Solid.strict_ball A K kn
  have marks : ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
      H (K.curve a) < H x ∧ H x < H (K.curve b) ∧ H (K.curve c) < H x ∧ H x < H (K.curve d) := by
    rcases h x (Metric.mem_ball_self p) H ne with
      ⟨i,j,k,l,ij,jk,kl,a,b,c,d⟩ | ⟨i,j,k,l,ij,jk,kl,a,b,c,d⟩
    · refine ⟨_,_,_,t i+1,ord jk,ord kl,by linarith [(m i).1,(m l).2],by linarith [ord ij],?_⟩
      rw [K.periodic]
      exact ⟨sub_neg.mp b,sub_pos.mp c,sub_neg.mp d,sub_pos.mp a⟩
    simp only [Pi.neg_apply,neg_pos,neg_neg_iff_pos] at a b c d
    exact ⟨_,_,_,_,ord ij,ord jk,ord kl,by linarith [(m i).1,(m l).2],
      sub_neg.mp a,sub_pos.mp b,sub_neg.mp c,sub_pos.mp d⟩
  obtain ⟨a,b,c,d,ab,bc,cd,da,l,u,n,v⟩ := marks
  obtain ⟨r,⟨lo,hi⟩,out⟩ := (Ioo_infinite (lt_min u v)).exists_notMem_finite fin
  exact ⟨a,b,c,d,r,out,ab,bc,cd,da,l.trans lo,(lt_min_iff.mp hi).1,n.trans lo,(lt_min_iff.mp hi).2⟩

end
end Tame

end
