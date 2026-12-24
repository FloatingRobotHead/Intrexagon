module

public import Intrexagon.GermDisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Sides Poly Banks Subdivision
noncomputable section
variable {x y : R3} {S D L U V W : Set R3} {f g : R3 → ℝ} {e : Plane → R3}

def pointsInto (f : R3 → ℝ) (U : Set R3) (x : R3) := ∀ᶠ y in 𝓝 x, y ∈ U → 0 < f y

theorem local_points (p : Nearby S f x) (q : LocalSide U x) (i : x ∈ closure U)
    (m : Disjoint U S) : pointsInto f U x ∨ pointsInto (-f) U x := by
  let B := {y | Signed S f y}
  obtain ⟨A,r,c,l⟩ := q B p
  obtain ⟨M,n,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp l
  obtain ⟨z,t,h⟩ := mem_closure_iff_nhds.mp i M n
  have v : ∀ᶠ y in 𝓝 x, y ∈ U → f y = f z := by
    filter_upwards [n] with y a j
    exact Signed.constant (D:=B) (S:=S) c
      (fun _ k => ⟨(r k).1,disjoint_left.mp m (r k).2⟩)
      (fun _ w => w) (b ⟨a,j⟩) (b ⟨t,h⟩)
  rcases (((r (b ⟨t,h⟩)).1).2 (disjoint_left.mp m h)).1 with e|e
  · exact Or.inl (v.mono fun _ a k => by rw [a k,e]; exact one_pos)
  exact Or.inr (v.mono fun _ a k => by rw [Pi.neg_apply,a k,e,neg_neg]; exact one_pos)

theorem outward (p : ∀ x ∈ L, Nearby S f x) (q : Split W U V)
    (c : IsPreconnected (L ∩ closure U)) (m : Disjoint U S) (j : L ⊆ S) :
    ∃ g, (∀ x ∈ L, Nearby S g x) ∧ (∀ x ∈ L, ∀ᶠ y in 𝓝 x,
      0 < g y → y ∉ S ∪ closure U) := by
  have a (x) (i : x ∈ L ∩ closure U) : x ∈ W :=
    (q.left.edge.subset i.2).resolve_left (disjoint_right.mp m (j i.1))
  have o (f) : IsOpen {x | pointsInto f U x} := isOpen_setOfPred_eventually_nhds
  have sep : Disjoint ((L ∩ closure U) ∩ {x | pointsInto f U x})
      ((L ∩ closure U) ∩ {x | pointsInto (-f) U x}) := by
    apply disjoint_left.mpr
    rintro x ⟨i,r⟩ ⟨_,s⟩
    obtain ⟨y,⟨e,h⟩,u⟩ := q.left.meet (a _ i) (inter_mem r s)
    exact (neg_pos.mp (h u)).not_gt (e u)
  have alt : L ∩ closure U ⊆ {x | pointsInto f U x} ∨
      L ∩ closure U ⊆ {x | pointsInto (-f) U x} := by
    apply isPreconnected_iff_subset_of_disjoint.mp c _ _ (o _) (o _)
      (fun x i => local_points (p x i.1) (q.left.near _ (a x i)) i.2 m)
    exact not_nonempty_iff_eq_empty.mp (by
      rintro ⟨x,k,h,t⟩
      exact disjoint_left.mp sep ⟨k,h⟩ ⟨k,t⟩)
  obtain ⟨g,l,r⟩ : ∃ g, (∀ x ∈ L, Nearby S g x) ∧ ∀ x ∈ L ∩ closure U,
      ∀ᶠ y in 𝓝 x, y ∈ U → g y < 0 := by
    rcases alt with h|h
    · exact ⟨-f,fun x i => Filter.Eventually.mono (p x i) fun _ m => m.neg,
        fun _ i => Filter.Eventually.mono (h i) fun _ t b => neg_lt_zero.mpr (t b)⟩
    exact ⟨f,p,fun _ i => Filter.Eventually.mono (h i) fun _ t b => neg_pos.mp (t b)⟩
  refine ⟨g,l,fun x i => ?_⟩
  have e : ∀ᶠ y in 𝓝 x, y ∈ U → g y < 0 := by
    by_cases t : x ∈ closure U
    · exact r _ ⟨i,t⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds t] with y n u
    exact (n (subset_closure u)).elim
  filter_upwards [l x i,e.eventually_nhds] with y s n h
  have v : y ∉ S := fun t => h.ne' (s.1 t).1
  refine not_or.mpr ⟨v,?_⟩
  intro b
  obtain ⟨z,⟨k,t⟩,u⟩ := mem_closure_iff_nhds.mp b _ (inter_mem n (s.2 v).2)
  exact (k u).not_ge (t.symm ▸ h.le)

end
end Tame.Cut

end
