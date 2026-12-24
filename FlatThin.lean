module
public import TerminalEuler
public import FlatLoop
public import DiskOrientation
public import Piece

@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Tower Terminal Position
open scoped Classical
noncomputable section

variable {γ : T → StandardDisk} (D : FlatLoop γ)

theorem star_exact : CoversExact D.star := by
  letI := disk_contractible
  apply D.K.star_cover D.e
  intro p _
  let A : Stage StandardDisk := ⟨StandardDisk,id,continuous_id⟩
  obtain ⟨g,cg,lift⟩ := contractible_lift p.cov p.onto A.f A.cf
  exact p.multi (injective_of_section p.cov cg lift)

theorem star_thin (S : Skeleton) (E : Fin S.e ≃ Overlap D.star 2)
    (T' : Fin S.f ≃ Overlap D.star 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T' t).val) :
    S.thin Finset.univ := by
  obtain ⟨u,inj⟩ := disk_orientation D.e.symm
  intro a
  obtain ⟨i,j,ij,edge⟩ := Finset.card_eq_two.mp (E a).property.1
  let C := Finset.univ.filter fun t => a ∈ S.sidesOf t
  have third (t : Fin S.f) (ht : t ∈ C) :
      ∃ k, i ≠ k ∧ j ≠ k ∧ present D.K {i,j,k} ∧ (T' t).val = {i,j,k} := by
    obtain ⟨k,off,h⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨(sides a t).mp (Finset.mem_filter.mp ht).2,by rw [(E a).property.1,(T' t).property.1]⟩
    rw [edge] at off h
    have out : k ≠ i ∧ k ≠ j := by simpa using off
    have eq : (T' t).val = {i,j,k} := by
      rw [← h,Finset.insert_comm,Finset.pair_comm k j]
    obtain ⟨z,hz⟩ := (T' t).property.2
    rw [eq] at hz
    exact ⟨k,out.1.symm,out.2.symm,⟨_,(D.e.symm z).property,
      fun l hl => (D.in_star_iff z l).mp (hz l hl)⟩,eq⟩
  have : Nonempty D.V := ⟨i⟩
  choose! k left right has eq using third
  change C.card ≤ 2
  rw [← Set.ncard_coe_finset]
  let sign (t : Fin S.f) := decide (0 < u.mag i j (k t))
  have mono : InjOn sign (↑C : Set (Fin S.f)) := by
    intro t ht r hr same
    suffices k t = k r from T'.injective (Subtype.ext (by rw [eq t ht,eq r hr,this]))
    by_contra h
    have neg := inj.adj ij (left t ht) (right t ht) (left r hr) (right r hr)
      h (has t ht) (has r hr)
    rcases mul_neg_iff.mp neg with ⟨plus,minus⟩|⟨minus,plus⟩ <;>
      simp [sign,plus,minus.not_gt] at same
  rw [← mono.ncard_image]
  simpa using ncard_le_ncard (subset_univ (sign '' (↑C : Set (Fin S.f))))

theorem thin (N : Numbered D.star) : N.sk.thin Finset.univ :=
  D.star_thin N.sk N.E N.T N.sides

theorem exactness (N : Numbered D.star) : N.sk.AllExact :=
  N.nerve.exact_of_equiv N.v D.star_exact

end
end WeakSakuma.FlatLoop
end
