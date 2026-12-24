module

public import Intrexagon.CutBand
public import Intrexagon.ShaveLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f : R3 → ℝ} {a b d e : Plane → R3}

def SameAt (A B : Set R3) (x : R3) := ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B

theorem SameAt.symm (h : SameAt S T x) : SameAt T S x := Filter.Eventually.mono h fun _ e => e.symm
theorem SameAt.trans (h : SameAt S T x) (k : SameAt T V x) : SameAt S V x :=
  (Filter.Eventually.and h k).mono fun _ r => r.1.trans r.2
theorem SameAt.self (h : SameAt S T x) : x ∈ S ↔ x ∈ T := by
  unfold SameAt at h
  exact h.self_of_nhds
theorem SameAt.refl (S : Set R3) (x : R3) : SameAt S S x := Eventually.of_forall fun _ => Iff.rfl

theorem remove_disk (p : Round S) (q : Pair d a) (m : d '' slab ⊆ S)
    (s : IsClosed (S ∩ a '' inner)) (o : IsOpen U) (l : d '' slab ⊆ U) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ EqOn E id Uᶜ ∧
      S ∩ E '' (d '' slab ∪ a '' slab) = S ∩ a '' inner ∧
      ∀ y ∈ S ∩ a '' inner, SameAt (E '' (d '' slab ∪ a '' slab)) (a '' slab) y := by
  obtain ⟨D,f,k,e,w,t,r⟩ := side_band p q s
  obtain ⟨V,v,i,c⟩ := normal_exists_closure_subset q.a.compact.isClosed
    (o.inter k.isOpen_compl) (show d '' slab ⊆ U ∩ Dᶜ from fun _ h => ⟨l h,disjoint_left.mp e h⟩)
  have one : Weight S ∅ (fun _ => 1) :=
    ⟨continuousOn_const,Writes.const _ id 1,fun _ _ => zero_le_one,by simp⟩
  obtain ⟨E,b,_,pos⟩ := one.raise_set (empty_subset _) p t q.a.compact m v i
  have z := fun y n => pos y n (notMem_empty y)
  have sub : V ⊆ U ∩ Dᶜ := subset_closure.trans c
  have fixed (y) (u : y ∈ S ∩ a '' inner) : y ∉ closure V := fun n => (c n).2 (w u)
  have keep (y) (u : y ∈ S ∩ a '' inner) : E y = y :=
    b.off (show y ∉ V from fun n => fixed y u (subset_closure n))
  refine ⟨E,b.pl,b.off.mono (compl_subset_compl.mpr (sub.trans inter_subset_left)),?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨h,y,j,rfl⟩
      have n := ((t _).1 h).1
      have a0 : y ∉ d '' slab := fun u => (z y u).ne' n
      have a1 : y ∈ a '' inner := by
        have y0 := j.resolve_left a0
        rw [Disk.split,← q.same_rim] at y0
        apply y0.resolve_right
        rw [range_comp]
        exact fun u => a0 (image_mono rim_subset_slab u)
      have d0 : y ∈ D := by
        by_contra nc
        exact (lt_of_lt_of_le (r y a1 nc) (b.grows y)).ne' n
      have ey : E y = y := b.off (show y ∉ V from fun l => (sub l).2 d0)
      exact ⟨h,ey.symm ▸ a1⟩
    exact fun y j => ⟨j.1,y,Or.inr (image_mono inner_slab j.2),keep _ j⟩
  intro y u
  refine SameAt.trans (fixed_germ b.off (fixed _ u) _) ?_
  filter_upwards [q.a.compact.isClosed.isOpen_compl.mem_nhds
    (show y ∉ d '' slab from disjoint_left.mp q.symm.miss u.2)] with z h
  exact or_iff_right h

theorem glued_near (q : Pair d a) (h : x ∈ a '' inner) :
    SameAt (d '' slab ∪ a '' slab) (a '' slab) x := by
  filter_upwards [q.a.compact.isClosed.isOpen_compl.mem_nhds
    (show x ∉ d '' slab from disjoint_left.mp q.symm.miss h)] with z t
  exact or_iff_right t

theorem disk_near (q : Pair d a) (h : x ∈ d '' inner) :
    SameAt (d '' slab ∪ a '' slab) (d '' slab) x := by
  rw [union_comm]
  exact glued_near q.symm h

end
end Tame.Cut

end
