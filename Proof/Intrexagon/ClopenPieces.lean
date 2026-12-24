module

public import Mathlib.Topology.Separation.Regular

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T4Space X]

def Thin (P : Set X) := ∃ H : ℕ → Set X, (∀ n, IsCompact (H n) ∧ IsTotallyDisconnected (H n)) ∧
  P ⊆ ⋃ n, H n

omit [T4Space X] in
theorem thin_of_boxes {P : Set X} {ι : Type} [Nonempty ι] [Countable ι] (H : ι → Set X)
    (h : ∀ u ∈ P, ∃ i, u ∈ H i ∧ IsCompact (H i) ∧ IsTotallyDisconnected (H i)) : Thin P := by
  classical
  obtain ⟨s,m⟩ := exists_surjective_nat ι
  let ok i := IsCompact (H i) ∧ IsTotallyDisconnected (H i)
  refine ⟨fun n => if ok (s n) then H (s n) else ∅,?_,?_⟩
  · intro n
    dsimp only
    split
    · assumption
    exact ⟨isCompact_empty,isTotallyDisconnected_empty⟩
  intro u mu
  obtain ⟨i,mi,good⟩ := h u mu
  obtain ⟨n,rfl⟩ := m i
  exact mem_iUnion.mpr ⟨n,by simpa only [ite_eq_left (show ok _ from good)] using mi⟩

structure Sides (X : Type) [TopologicalSpace X] where
  A : Set X
  B : Set X
  ca : IsClosed A
  cb : IsClosed B
  sep : Disjoint A B

private theorem Sides.cover (s : Sides X) {H : Set X} (c : IsCompact H)
    (d : IsTotallyDisconnected H) :
    ∃ t : Sides X, s.A ⊆ t.A ∧ s.B ⊆ t.B ∧ H ⊆ t.A ∪ t.B := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp c
  have : TotallyDisconnectedSpace H := totallyDisconnectedSpace_subtype_iff.mpr d
  let f := (Subtype.val : H → X)
  obtain ⟨U,u,a,b⟩ := exists_clopen_of_closed_subset_open
    (s.ca.preimage continuous_subtype_val) (s.cb.isOpen_compl.preimage (show Continuous f from
    continuous_subtype_val)) (fun _ m => disjoint_left.mp s.sep m)
  have e : Disjoint (s.A ∪ f '' U) (s.B ∪ f '' Uᶜ) := by
    apply disjoint_left.mpr
    rintro x (xA|⟨y,yU,rfl⟩) (xB|⟨z,zU,e⟩)
    · exact disjoint_left.mp s.sep xA xB
    · exact zU (a (by change f z ∈ s.A; rwa [e]))
    · exact b yU xB
    · exact zU ((show z = y from Subtype.ext e).symm ▸ yU)
  refine ⟨⟨_,_,s.ca.union (u.isClosed.isCompact.image continuous_subtype_val).isClosed,
    s.cb.union (u.compl.isClosed.isCompact.image continuous_subtype_val).isClosed,e⟩,
    subset_union_left,subset_union_left,?_⟩
  intro x m
  by_cases z : (⟨x,m⟩ : H) ∈ U
  · exact Or.inl (Or.inr ⟨_,z,rfl⟩)
  exact Or.inr (Or.inr ⟨⟨x,m⟩,z,rfl⟩)

private theorem Sides.enlarge (s : Sides X) :
    ∃ t : Sides X, s.A ⊆ interior t.A ∧ s.B ⊆ interior t.B := by
  obtain ⟨U,o,a,b⟩ := normal_exists_closure_subset s.ca s.cb.isOpen_compl
    (fun _ m => disjoint_left.mp s.sep m)
  obtain ⟨V,q,v,u⟩ := normal_exists_closure_subset s.cb isClosed_closure.isOpen_compl
    (show s.B ⊆ (closure U)ᶜ from fun _ m n => b n m)
  exact ⟨⟨_,_,isClosed_closure,isClosed_closure,disjoint_left.mpr (fun _ m n => u n m)⟩,
    a.trans (interior_maximal subset_closure o),v.trans (interior_maximal subset_closure q)⟩

private theorem Sides.grow (s : Sides X) {H : Set X} (c : IsCompact H)
    (d : IsTotallyDisconnected H) :
    ∃ t : Sides X, s.A ⊆ interior t.A ∧ s.B ⊆ interior t.B ∧
      H ⊆ interior t.A ∪ interior t.B := by
  obtain ⟨u,a,b,j⟩ := s.cover c d
  obtain ⟨t,k,l⟩ := u.enlarge
  exact ⟨t,a.trans k,b.trans l,j.trans (union_subset_union k l)⟩

variable {P A B : Set X}

theorem Thin.separate (h : Thin P) (a : IsClosed A) (b : IsClosed B) (ab : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V ∧ P ⊆ U ∪ V := by
  obtain ⟨H,c,sub⟩ := h
  choose step ok using fun n (s : Sides X) => s.grow (c n).1 (c n).2
  let s : ℕ → Sides X := Nat.rec ⟨A,B,a,b,ab⟩ step
  have e (n : ℕ) : (s n).A ⊆ interior (s (n+1)).A ∧ (s n).B ⊆ interior (s (n+1)).B ∧
      H n ⊆ interior (s (n+1)).A ∪ interior (s (n+1)).B := ok n (s n)
  have ma : Monotone fun n => (s n).A :=
    monotone_nat_of_le_succ fun n => (e n).1.trans interior_subset
  have mb : Monotone fun n => (s n).B :=
    monotone_nat_of_le_succ fun n => (e n).2.1.trans interior_subset
  refine ⟨⋃ n, interior (s n).A,⋃ n, interior (s n).B,isOpen_iUnion fun _ => isOpen_interior,
    isOpen_iUnion fun _ => isOpen_interior,?_,(e 0).1.trans (subset_iUnion (fun n => interior (s n).A) (0+1)),
    (e 0).2.1.trans (subset_iUnion (fun n => interior (s n).B) (0+1)),?_⟩
  · exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j =>
      ((s (max i j)).sep).mono (interior_subset.trans (ma (le_max_left _ _)))
        (interior_subset.trans (mb (le_max_right _ _)))
  exact sub.trans (iUnion_subset fun i => (e i).2.2.trans
    (union_subset_union (subset_iUnion (fun n => interior (s n).A) (i+1)) (subset_iUnion (fun n => interior (s n).B) (i+1))))

theorem Thin.isolated (h : Thin P) (b : IsClosed B) {D : Set X}
    (c : IsPreconnected D) (sub : D ⊆ B ∪ P) {u : X} (m : u ∈ D) (off : u ∉ B) :
    D.Subsingleton := by
  suffices ∀ v ∈ D, u = v from fun x mx y my => (this x mx).symm.trans (this y my)
  intro v mv
  by_contra ne
  obtain ⟨U,V,o,q,d,l,r,cover⟩ := h.separate (isClosed_singleton (x := u))
    (b.union (isClosed_singleton (x := v)))
    (disjoint_singleton_left.mpr (show u ∉ B ∪ {v} from fun z => z.elim off ne))
  have all : D ⊆ U ∪ V := sub.trans (union_subset
    ((show B ⊆ B ∪ {v} from subset_union_left).trans (r.trans subset_union_right)) cover)
  have choice := isPreconnected_iff_subset_of_disjoint.mp c U V o q all (by rw [d.inter_eq,inter_empty])
  exact choice.elim (fun f => disjoint_left.mp d (f mv) (r (Or.inr rfl)))
    (fun f => disjoint_left.mp d (l rfl) (f m))

theorem Thin.disconnected (h : Thin P) : IsTotallyDisconnected P := by
  intro D sub c
  rcases D.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · exact subsingleton_empty
  exact h.isolated isClosed_empty c (sub.trans subset_union_right) m (notMem_empty x)

end
end Tame.Graph

end
