module
public import FaceChain
public import FaceBoundary
public import SimpleCycle
public import Triangulate

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

variable {V X : Type} (U : V → Set X)

abbrev LinkVertex (v : V) := {i : V // i ≠ v ∧ (U v ∩ U i).Nonempty}

abbrev linkFamily (v : V) (i : LinkVertex U v) := U v ∩ U i.val

namespace Overlap
open scoped Classical
variable (v : V) {k l : ℕ}

def dropVertex (s : {s : Overlap U (k+1) // v ∈ s.val}) :
    Overlap (linkFamily U v) k := by
  let P (i : V) := i ≠ v ∧ (U v ∩ U i).Nonempty
  refine ⟨s.val.val.subtype P, ?_⟩
  obtain ⟨x,hx⟩ := s.val.property.2
  refine ⟨?_,x,fun i hi => ⟨hx _ s.property,hx i.val (Finset.mem_subtype.mp hi)⟩⟩
  have eq : s.val.val.filter P = s.val.val.erase v := by
    ext i
    rw [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,x,hx _ s.property,hx _ h.2⟩⟩
  rw [Finset.card_subtype,eq,Finset.card_erase_of_mem s.property,s.val.property.1,Nat.add_sub_cancel]

theorem drop_sub {s : {s : Overlap U (k+1) // v ∈ s.val}}
    {t : {t : Overlap U (l+1) // v ∈ t.val}} :
    (dropVertex U v s).val ⊆ (dropVertex U v t).val ↔ s.val.val ⊆ t.val.val := by
  constructor
  · intro h i hi
    by_cases e : i = v
    · exact e.symm ▸ t.property
    obtain ⟨x,hx⟩ := s.val.property.2
    have m : (⟨i,e,x,hx _ s.property,hx i hi⟩ : LinkVertex U v) ∈ (dropVertex U v s).val := Finset.mem_subtype.mpr hi
    exact Finset.mem_subtype.mp (h m)
  intro h _ hi
  exact Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hi))

theorem drop_inj : Injective (dropVertex U v (k := k)) := by
  intro s t h
  refine Subtype.ext (Subtype.ext (Finset.Subset.antisymm
    ((drop_sub U v).mp ?_) ((drop_sub U v).mp ?_)))
  · rw [h]
  rw [h]

theorem drop_surj (h : 0 < k) : Surjective (dropVertex U v (k := k)) := by
  intro y
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (y.property.1.symm ▸ h)
  obtain ⟨x,hx⟩ := y.property.2
  let f := Embedding.subtype (fun i : V => i ≠ v ∧ (U v ∩ U i).Nonempty)
  let s := insert v (y.val.map f)
  have n : v ∉ y.val.map f := by
    intro e
    obtain ⟨i,_,p⟩ := Finset.mem_map.mp e
    exact i.property.1 p
  have card : s.card = k+1 := by
    rw [show s = _ from rfl,Finset.card_insert_of_notMem n,Finset.card_map,y.property.1]
  have all (w) (hw : w ∈ s) : x ∈ U w := by
    rcases Finset.mem_insert.mp hw with rfl|q
    · exact (hx i hi).1
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp q
    exact (hx i hi).2
  let t : Overlap U (k+1) := ⟨s,card,x,all⟩
  refine ⟨⟨t,Finset.mem_insert_self _ _⟩,Subtype.ext ?_⟩
  ext i
  change i ∈ s.subtype (fun i => i ≠ v ∧ (U v ∩ U i).Nonempty) ↔ i ∈ y.val
  rw [Finset.mem_subtype,Finset.mem_insert,or_iff_right i.property.1]
  exact Finset.mem_map' f

end Overlap

theorem sum_links [Fintype V] (k : ℕ) (pos : 0 < k) :
    (∑ v : V, (Nat.card (Overlap (linkFamily U v) k) : ℤ)) =
      (k+1 : ℤ) * Nat.card (Overlap U (k+1)) := by
  classical
  have count (v : V) : (Nat.card (Overlap (linkFamily U v) k) : ℤ) =
      ∑ s : Overlap U (k+1), if v ∈ s.val then (1:ℤ) else 0 := by
    let eq := Equiv.ofBijective (Overlap.dropVertex U v)
      ⟨Overlap.drop_inj U v,Overlap.drop_surj U v pos⟩
    rw [← Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  simp_rw [count]
  rw [Finset.sum_comm]
  have flags (s : Overlap U (k+1)) :
      (∑ v : V, if v ∈ s.val then (1:ℤ) else 0) = (k+1 : ℤ) := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,s.property.1]
    simp
  simp_rw [flags]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_comm]

end
end WeakSakuma.Terminal
end
