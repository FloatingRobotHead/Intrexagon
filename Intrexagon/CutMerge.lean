module

public import Intrexagon.CutErase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U D K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

theorem first_essential (p : Cyclic K) (c : IsClosed K) (s : Through K S x y)
    (t : Through K T u v) (k : Disjoint (S ∩ T) K) (z : Cross S T) (j : Apart S u v)
    (o : IsOpen U) (i : S ⊆ U) (l : T ⊆ U) :
    ∃ B d e a b, First K S B x y u v d e a b ∧ x ∈ face d ∧ B ⊆ U ∧
      SameAt B T u ∧ SameAt B T v ∧ S ∩ B ⊆ S ∩ T := by
  classical
  let P (n : ℕ) := ∃ B C, Through K B u v ∧ Cross S B ∧ Rings (S ∩ B) C ∧ C.ncard = n ∧
      B ⊆ U ∧ SameAt B T u ∧ SameAt B T v ∧ S ∩ B ⊆ S ∩ T
  obtain ⟨C,w⟩ := crossing s.round t.round z
  have h : ∃ n, P n :=
    ⟨_,T,C,t,z,w,rfl,l,SameAt.refl _ _,SameAt.refl _ _,Subset.rfl⟩
  obtain ⟨B,J,t',z',q,r,a0,b0,b1,g⟩ := Nat.find_spec h
  have m := j.inter t'.round.connected t'.first.sheet t'.last.sheet
  obtain ⟨d,e,a,b,f,y0⟩ := first_cap s t' (k.mono_left g) q m
  refine ⟨B,d,e,a,b,f,?_,a0,b0,b1,g⟩
  refine f.left_side.resolve_right fun n => ?_
  obtain ⟨B',M,t0,sub,z0,eq,w0,lt,_,gu,gv⟩ :=
    erasing p c z' f n q y0 o (f.fixed.left.trans i)
  have s0 : S ∩ B' ⊆ S ∩ B := eq.subset.trans
    (fun _ k => ⟨k.1,f.other.left (face_sub _ k.2)⟩)
  have small : P M.ncard := ⟨B',M,t0,z0,w0,rfl,sub.trans (union_subset Subset.rfl a0),
    gu.trans b0,gv.trans b1,s0.trans g⟩
  exact lt.not_ge (r.symm ▸ Nat.find_min' h small)

theorem position_away (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (o : IsOpen U) (l : T ⊆ U) :
    ∃ B, Through K B u v ∧ Cross S B ∧ B ⊆ U ∧ ∀ z ∈ K, SameAt B T z := by
  obtain ⟨D,f,m,g⟩ := normal_exists_closure_subset
    (s.round.compact.isClosed.inter t.round.compact.isClosed)
    (o.inter c.isOpen_compl) (show S ∩ T ⊆ U ∩ Kᶜ from fun _ h => ⟨l h.2,disjoint_left.mp k h⟩)
  obtain ⟨E,b,e,q⟩ := position s.round t.round f m
  have n (y) (a : y ∈ K) : y ∉ closure D := fun w => (g w).2 a
  exact ⟨_,t.preserve b (fun x a => eq_off e (n x a)),q,
    support_image e l ((subset_closure.trans g).trans inter_subset_left),
    fun z a => fixed_germ e (n z a) T⟩

theorem merge (p : Cyclic K) (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (j : Apart S u v) (o : IsOpen U) (i : S ⊆ U) (l : T ⊆ U) :
    ∃ B, Through K B x v ∧ B ⊆ U ∧ SameAt B S x ∧ SameAt B T v := by
  obtain ⟨D,t0,z,a0,w⟩ := position_away c s t k o l
  have n : Disjoint (S ∩ D) K := disjoint_left.mpr fun z h a =>
    disjoint_left.mp k ⟨h.1,(w z a).self.mp h.2⟩ a
  obtain ⟨B,d,e,a,b,h,m,r,_,q,_⟩ := first_essential p c s t0 n z j o i a0
  exact ⟨_,h.merged p m,union_subset (h.fixed.left.trans i) (h.other.left.trans r),
    (h.front.near m).trans (h.fixed.near m).symm,
    ((h.front.symm.near h.end_t).trans (h.other.near h.end_t).symm).trans
      (q.trans (w v t.last.knot))⟩

end
end Tame.Cut

end
