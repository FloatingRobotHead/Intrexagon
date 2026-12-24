module

public import Intrexagon.BankSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric Sides
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S U V A B W : Set X} {x : X} {f : X → ℝ}

theorem boundary_meet [PreconnectedSpace X] (o : IsOpen U) (e : closure U = U ∪ S)
    (m : Disjoint U S) (n : S.Nonempty) (a : IsOpen A) (b : IsOpen B)
    (c : U ⊆ A ∪ B) (d : U ∩ (A ∩ B) = ∅) (w : (U ∩ A).Nonempty) :
    (S ∩ closure (U ∩ A)).Nonempty := by
  by_contra j
  have k : IsClosed (U ∩ A) := isClosed_of_closure_subset (by
    intro y i
    have u := (e.subset (closure_mono inter_subset_left i)).resolve_right fun h => j ⟨y,h,i⟩
    refine ⟨u,(c u).resolve_right ?_⟩
    intro t
    obtain ⟨z,l,h,g⟩ := mem_closure_iff_nhds.mp i _ (b.mem_nhds t)
    exact notMem_empty _ (d.subset ⟨h,g,l⟩))
  obtain ⟨y,i⟩ := n
  have r : IsClopen (U ∩ A) := ⟨k,o.inter a⟩
  exact disjoint_right.mp m i (show y ∈ U ∩ A by rw [r.eq_univ w]; trivial).1

theorem connected_of_near [PreconnectedSpace X] (s : IsConnected S)
    (o : IsOpen U) (e : closure U = U ∪ S) (m : Disjoint U S)
    (l : ∀ x ∈ S, LocalSide U x) : IsPreconnected U := by
  intro A B a b c h j
  by_contra k
  have d : U ∩ (A ∩ B) = ∅ := not_nonempty_iff_eq_empty.mp k
  have i := boundary_meet o e m s.1 a b c d h
  have r := boundary_meet o e m s.1 b a (c.trans (union_comm A B).subset)
    (by rw [inter_comm B,d]) j
  have u : S ⊆ closure (U ∩ A) ∪ closure (U ∩ B) := by
    rw [← closure_union, ← inter_union_distrib_left,inter_eq_self_of_subset_left c,e]
    exact subset_union_right
  obtain ⟨z,t,g,w⟩ := isPreconnected_closed_iff.mp s.2 _ _
    isClosed_closure isClosed_closure u i r
  obtain ⟨D,y,p,q⟩ := l z t _ univ_mem
  obtain ⟨M,n,v⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp q
  obtain ⟨x,i₁,j₁,h₁⟩ := mem_closure_iff_nhds.mp g _ n
  obtain ⟨y',i₂,j₂,h₂⟩ := mem_closure_iff_nhds.mp w _ n
  obtain ⟨_,f,o⟩ := p A B a b (fun _ i => c (y i).2) ⟨x,v ⟨i₁,j₁⟩,h₁⟩ ⟨y',v ⟨i₂,j₂⟩,h₂⟩
  exact k ⟨_,(y f).2,o⟩

theorem local_positive (s : ∀ x, Signed S f x) (t : Two S x) (i : x ∈ S) :
    LocalSide {x | 0 < f x} x := by
  intro D m
  obtain ⟨L,h,R,k,a,b,q⟩ := t D m
  have j {V : Set X} (c : IsPreconnected V) (r : V ⊆ D \ S) :
      ∀ x ∈ V, ∀ y ∈ V, f x = f y :=
    fun _ l _ n => Signed.constant c r (fun z _ => s z) l n
  obtain ⟨_,v,w⟩ := (s x).1 i
  obtain ⟨y,p,l⟩ := (v.and_eventually q).exists
  obtain ⟨z,r,n⟩ := (w.and_eventually q).exists
  have g : ∀ᶠ y in 𝓝[{x | 0 < f x}] x, y ∈ L ∪ R := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds q,self_mem_nhdsWithin] with u y h
    exact y (fun m => (show 0 < f u from h).ne' ((s u).1 m).1)
  rcases two_values (j a h) (j b k)
      ⟨y,l (fun m => by linarith [((s y).1 m).1]),p⟩
      ⟨z,n (fun m => by linarith [((s z).1 m).1]),r⟩ with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨L,fun w m => ⟨(h m).1,show 0 < f w by rw [u m]; exact one_pos⟩,a,?_⟩
    filter_upwards [g,self_mem_nhdsWithin] with w t m
    exact t.resolve_right (fun j => by have : 0 < f w := m; rw [v j] at this; norm_num at this)
  refine ⟨R,fun w m => ⟨(k m).1,show 0 < f w by rw [v m]; exact one_pos⟩,b,?_⟩
  filter_upwards [g,self_mem_nhdsWithin] with w t m
  exact t.resolve_left (fun j => by have : 0 < f w := m; rw [u j] at this; norm_num at this)

end
end Tame.Banks

end
