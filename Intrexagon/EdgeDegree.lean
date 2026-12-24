module

public import Intrexagon.EdgeSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z u v a b p : R3}

theorem Clear.way (h : Clear K M a b) (r : x ∈ segment ℝ a b) (k : x ≠ a) :
    ray x a ∈ ways K x :=
  ⟨a,k.symm,((convex_segment a b).segment_subset r (left_mem_segment _ _ _)).trans h.sub,rfl⟩

theorem rev (h : x ∈ segment ℝ a b) : x ∈ segment ℝ b a := by rwa [segment_symm]

theorem Clear.two (h : Clear K M a b) (p : Wire K)
    (r : x ∈ segment ℝ a b) (k : x ≠ a) (l : x ≠ b) :
    ways K x = {ray x a,ray x b} := by
  obtain ⟨u,v,e⟩ := p x (h.sub r)
  have s := h.way r k
  have t := h.symm.way (rev r) l
  have n := ray_distinct r k l
  rw [e.two] at s t ⊢
  simp only [mem_insert_iff,mem_singleton_iff] at s t
  ext y
  simp only [mem_insert_iff,mem_singleton_iff]
  grind

theorem Clear.meet (p : Wire K) (h : Clear K M a b) (m : Clear K M u v)
    (r : x ∈ segment ℝ a b) (j : x ∈ segment ℝ u v)
    (n : (a,b) ≠ (u,v)) (s : (a,b) ≠ (v,u)) : x = a ∨ x = b := by
  by_contra! k
  have l : x ∉ M := fun e => (h.no_mark r e).elim k.1 k.2
  have c : x ≠ u := fun e => l (e.symm ▸ m.left)
  have d : x ≠ v := fun e => l (e.symm ▸ m.right)
  have eq := (h.two p r k.1 k.2).symm.trans (m.two p j c d)
  rcases pair_eq_pair_iff.mp eq with ⟨f,g⟩|⟨f,g⟩
  · exact n (Prod.ext (h.equal m r k.1 j c f)
      (h.symm.equal m.symm (rev r) k.2 (rev j) d g))
  exact s (Prod.ext (h.equal m.symm r k.1 (rev j) d f)
    (h.symm.equal m (rev r) k.2 j c g))

theorem Marked.next (p : Marked K M) (m : x ∈ M) (r : u ∈ ways K x) :
    ∃ a, Clear K M x a ∧ ray x a = u := by
  obtain ⟨y,h,k,rfl⟩ := r
  let A := {s ∈ image2 (segment ℝ) M M | x ∉ s}
  have w : A.Finite := (p.finite.image2 (segment ℝ) p.finite).sep _
  let B := ⋃ s ∈ A, s
  have c : IsClosed B := w.isClosed_biUnion (by
    rintro s ⟨⟨a,_,b,_,rfl⟩,_⟩
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional).isClosed)
  have b : x ∉ B := fun e => by
    obtain ⟨s,t,l⟩ := mem_iUnion₂.mp e
    exact t.2 l
  obtain ⟨z,l,t,n⟩ := point_near h (c.isOpen_compl.mem_nhds b)
  obtain ⟨a,b,g,j⟩ := p.clear (k l)
  have e : x ∈ segment ℝ a b := by
    by_contra i
    exact t (mem_iUnion₂.mpr ⟨_,⟨⟨a,g.left,b,g.right,rfl⟩,i⟩,j⟩)
  rcases g.no_mark e m with rfl|rfl
  · exact ⟨_,g,(ray_eq j n).symm.trans (ray_eq l n)⟩
  exact ⟨_,g.symm,(ray_eq (rev j) n).symm.trans (ray_eq l n)⟩

theorem Clear.same (p : Clear K M x a) (q : Clear K M x b) (t : ray x a = ray x b) :
    a = b := by
  apply p.symm.equal q.symm (right_mem_segment _ _ _) p.ne (right_mem_segment _ _ _) q.ne t

theorem Marked.partner (p : Marked K M) (h : Clear K M x a) :
    ∃ b, Clear K M x b ∧ b ≠ a ∧ ∀ y, Clear K M x y → y = a ∨ y = b := by
  obtain ⟨u,v,t⟩ := p.wire x (h.sub (left_mem_segment ..))
  have w : ray x a ∈ ways K x := ⟨a,h.ne.symm,h.sub,rfl⟩
  have other : ∃ r, r ≠ ray x a ∧ ways K x = {ray x a, r} := by
    rw [t.two] at w ⊢
    rcases w with e|e
    · rw [e]
      exact ⟨_,t.apart.symm,rfl⟩
    rw [show ray x a = ray x v from e]
    exact ⟨_,t.apart,pair_comm _ _⟩
  obtain ⟨r,ne,eq⟩ := other
  obtain ⟨b,g,k⟩ := p.next h.left (show r ∈ ways K x by rw [eq]; simp)
  refine ⟨b,g,fun e => ne (k.symm.trans (congrArg (ray x) e)),fun y m => ?_⟩
  have l : ray x y ∈ ways K x := ⟨y,m.ne.symm,m.sub,rfl⟩
  rw [eq,← k] at l
  exact l.imp (m.same h) (m.same g)

end
end Tame.Edges

end
