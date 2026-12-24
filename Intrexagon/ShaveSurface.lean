module

public import Intrexagon.ShaveWeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U V D K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

theorem shrink_caps (p : Round S) (s : ∀ x, Signed S f x)
    (i : Disk d) (j : Disk e) (l : panel d ⊆ S) (r : panel e ⊆ S)
    (o : IsOpen U) (u : S ⊆ U) (z : IsClosed K) (k : S ∩ K ⊆ face d ∪ face e) :
    ∃ G : R3 ≃ₜ R3, PL.Both G ∧ G '' S ⊆ U ∧ EqOn G id (panel d ∪ panel e) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, G y = y) ∧ ∀ y ∈ G '' S, y ∈ panel d ∪ panel e ∨ 0 < f y := by
  obtain ⟨h,w⟩ := weight p i l
  obtain ⟨j₀,v⟩ := weight p j r
  obtain ⟨d',a,b⟩ := p.other i l
  obtain ⟨e',c,t⟩ := p.other j r
  have B : Divide S d d' := ⟨a,b⟩
  have C : Divide S e e' := ⟨c,t⟩
  have comp := a.b.compact.inter c.b.compact
  have sub : panel d' ∩ panel e' ⊆ S := inter_subset_left.trans B.right
  have m : panel d' ∩ panel e' ⊆ U ∩ Kᶜ := by
    rintro x n
    exact ⟨u (sub n),fun h => (k ⟨sub n,h⟩).elim
      (fun q => disjoint_left.mp B.miss q n.1) (fun q => disjoint_left.mp C.miss q n.2)⟩
  obtain ⟨V,op,y,q⟩ := normal_exists_closure_subset comp.isClosed (o.inter z.isOpen_compl) m
  obtain ⟨G,a₁,b₁,c₁⟩ := (w.join v).raise_set (union_subset l r) p s comp sub op y
  refine ⟨G,a₁.pl,support_image a₁.off u ((subset_closure.trans q).trans inter_subset_left),b₁,
    fun x m => eq_off a₁.off (fun i => (q i).2 m),?_⟩
  rintro _ ⟨x,i,rfl⟩
  by_cases n : x ∈ panel d ∪ panel e
  · exact Or.inl ((show G x = x from b₁ n).symm ▸ n)
  exact Or.inr (c₁ _ ⟨(B.union.subset i).resolve_left (fun t => n (Or.inl t)),
    (C.union.subset i).resolve_left (fun t => n (Or.inr t))⟩ n)

end
end Tame.Cut

end
