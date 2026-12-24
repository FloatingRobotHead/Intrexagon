module

public import Intrexagon.CutMerge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)} {b' d' e' : Plane → R3}
variable {u v z w : R3}

def Essential (S : Set R3) (C : Set (Set R3)) (x y : R3) :=
  ∀ ⦃d e⦄, Divide S d e → seam d ∈ C → x ∈ face e → y ∈ face e → False

theorem Essential.flip (h : Essential S C x y) : Essential S C y x :=
  fun _ _ p j k m => h p j m k

theorem Essential.sides (h : Essential S C x y) (s : Through K S x y)
    (q : Divide S d e) (l : seam d ∈ C) (c : Disjoint (seam d) K) (j : y ∈ face e) :
    x ∈ face d :=
  (q.cases s.first.sheet (disjoint_right.mp c s.first.knot)).resolve_right (fun k => h q l k j)

theorem inner_missing (s : Through K S x y) (w : Rings (S ∩ T) C)
    (n : ¬ Essential S C x y) :
    ∃ d e, Divide S d e ∧ seam d ∈ C ∧ x ∈ face e ∧ y ∈ face e ∧ Disjoint (face d) T := by
  unfold Essential at n
  push Not at n
  obtain ⟨d,e,q,j,i,k,_⟩ := n
  by_cases a : ((S ∩ T) ∩ face d).Nonempty
  · have h := restrict_face w inter_subset_left q j
    obtain ⟨d',e',p,l,m,t⟩ := innermost s.round h (inter_subset_left.trans inter_subset_left)
      s.last.sheet (fun r => disjoint_left.mp q.dis r.2 k) a
    have b := q.smaller p l.2 k m
    refine ⟨_,_,p,l.1,p.symm.out s.first.sheet (fun r => disjoint_left.mp q.dis (b r) i),m,
      disjoint_left.mpr ?_⟩
    exact fun _ u v => disjoint_left.mp t u ⟨⟨p.left (face_sub _ u),v⟩,b (face_sub _ u)⟩
  exact ⟨d,e,q,j,i,k,disjoint_left.mpr fun z u v => a ⟨z,⟨q.left (face_sub _ u),v⟩,u⟩⟩

theorem first_missing (s : Through K S x y) (t : Through K T u v) (z : Disjoint (S ∩ T) K)
    (w : Rings (S ∩ T) C) (n : ¬ Essential S C x y) :
    ∃ d e a b, First K S T x y u v d e a b ∧ seam d ∈ C ∧ x ∈ face e := by
  obtain ⟨d,e,p,l,i,j,f⟩ := inner_missing s w n
  have k := w.sub l
  obtain ⟨a,b,q,m,_,r⟩ := matched_division t.round p.a (k.trans inter_subset_right) t.last.sheet
    (disjoint_right.mp (z.mono_left k) t.last.knot)
  exact ⟨d,e,a,b,⟨s,t,z,p,q,m,f,j,r⟩,l,i⟩

theorem Essential.other (h : Essential S C x y) (p : Cyclic K)
    (s : Through K S x y) (t : Through K T u v) (z : Disjoint (S ∩ T) K)
    (w : Rings (S ∩ T) C) : Essential T C u v := by
  by_contra n
  rw [inter_comm] at w z
  obtain ⟨d,e,a,b,m,l,i⟩ := first_missing t s z w n
  exact h m.other.symm ((m.seam_eq.trans m.other.trace) ▸ l) (m.together p i) m.end_t

def Room (S A V : Set R3) (x y : R3) :=
  ∀ ⦃d e⦄, Divide S d e → seam d ⊆ A → x ∈ face e → y ∈ face e → panel d ⊆ V

theorem clean_rings (p : Cyclic K) (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (o : IsOpen U) (l : T ⊆ U)
    (g : IsOpen V) (a0 : U ⊆ V) (room : Room S (S ∩ U) V x y) :
    ∃ B C, Through K B u v ∧ B ⊆ V ∧ S ∩ B ⊆ S ∩ U ∧ Disjoint (S ∩ B) K ∧
      Rings (S ∩ B) C ∧ Essential S C x y ∧ Essential B C u v := by
  classical
  let P (n : ℕ) := ∃ B C, Through K B u v ∧ Cross S B ∧ Rings (S ∩ B) C ∧
    C.ncard = n ∧ B ⊆ V ∧ S ∩ B ⊆ S ∩ U ∧ Disjoint (S ∩ B) K
  obtain ⟨D,b,z,i,q⟩ := position_away c s t k o l
  obtain ⟨C,w⟩ := crossing s.round b.round z
  have h : ∃ n, P n := ⟨_,D,C,b,z,w,rfl,i.trans a0,inter_subset_inter_right S i,
    disjoint_left.mpr fun y m j => disjoint_left.mp k ⟨m.1,(q _ j).self.mp m.2⟩ j⟩
  obtain ⟨B,J,t',z',w',e,m,i',j⟩ := Nat.find_spec h
  have r : Essential S J x y := by
    by_contra n
    obtain ⟨d,e',a,b',u0,d0,f⟩ := first_missing s t' j w' n
    have sub := room u0.fixed ((w'.sub d0).trans i') f u0.end_s
    obtain ⟨B',M,t0,sub,z0,eq,w0,lt,_⟩ := erasing p c z' u0 f w' d0 g sub
    have v0 : S ∩ B' ⊆ S ∩ B := eq.subset.trans
      (fun _ k => ⟨k.1,u0.other.left (face_sub _ k.2)⟩)
    have small : P M.ncard := ⟨B',M,t0,z0,w0,rfl,sub.trans (union_subset Subset.rfl m),
      v0.trans i',j.mono_left v0⟩
    exact lt.not_ge (e.symm ▸ Nat.find_min' h small)
  exact ⟨B,J,t',m,i',j,w',r,r.other p s t' j w'⟩

end
end Tame.Cut

end
