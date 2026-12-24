module

public import Intrexagon.EdgeWire

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z u v a b p : R3}

structure Clear (K M : Set R3) (a b : R3) : Prop where
  left : a ∈ M
  right : b ∈ M
  ne : a ≠ b
  sub : segment ℝ a b ⊆ K
  free : Disjoint (openSegment ℝ a b) M

theorem Clear.symm (w : Clear K M a b) : Clear K M b a :=
  ⟨w.right,w.left,w.ne.symm,by rw [segment_symm]; exact w.sub,
    by rw [openSegment_symm]; exact w.free⟩

theorem gap {C : Set ℝ} (f : C.Finite) (a : 0 ∈ C) (b : 1 ∈ C) {t : ℝ}
    (m : t ∈ Icc (0:ℝ) 1) : ∃ s ∈ C, ∃ u ∈ C, s < u ∧ t ∈ Icc s u ∧ Disjoint (Ioo s u) C := by
  rcases m.2.eq_or_lt with l|l
  · obtain ⟨s,k⟩ := (f.inter_of_left (Iio 1)).isCompact.exists_isGreatest ⟨0,a,show (0:ℝ) < 1 from zero_lt_one⟩
    refine ⟨s,k.1.1,1,b,k.1.2,l.symm ▸ right_mem_Icc.mpr (le_of_lt k.1.2),?_⟩
    exact disjoint_left.mpr (fun _ p q => (k.2 ⟨q,p.2⟩).not_gt p.1)
  obtain ⟨s,k⟩ := (f.inter_of_left (Iic t)).isCompact.exists_isGreatest ⟨0,a,m.1⟩
  obtain ⟨u,j⟩ := (f.inter_of_left (Ioi t)).isCompact.exists_isLeast ⟨1,b,l⟩
  have e : s ≤ t := k.1.2
  have d : t < u := j.1.2
  refine ⟨s,k.1.1,u,j.1.1,e.trans_lt d,⟨e,d.le⟩,disjoint_left.mpr ?_⟩
  intro v h r
  rcases le_or_gt v t with p|p
  · exact h.1.not_ge (k.2 ⟨r,p⟩)
  exact h.2.not_ge (j.2 ⟨r,p⟩)

theorem Marked.clear (p : Marked K M) (h : x ∈ K) :
    ∃ a b, Clear K M a b ∧ x ∈ segment ℝ a b := by
  obtain ⟨a,i,b,j,n,s,l⟩ := p.cover _ h
  let g : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap a b
  have e : Injective g := AffineMap.lineMap_injective _ n
  rw [segment_eq_image_lineMap] at l s
  obtain ⟨t,k,rfl⟩ := l
  let C := g ⁻¹' M ∩ Icc 0 1
  have f : C.Finite := (p.finite.preimage e.injOn).inter_of_left _
  obtain ⟨v,r,w,q,u,y,m⟩ := gap f
    ⟨by simpa [g],left_mem_Icc.mpr zero_le_one⟩ ⟨by simpa [g],right_mem_Icc.mpr zero_le_one⟩ k
  refine ⟨g v,g w,⟨r.1,q.1,e.ne u.ne,?_,?_⟩,?_⟩
  · rw [← image_segment,segment_eq_Icc u.le]
    exact (image_mono (Icc_subset_Icc r.2.1 q.2.2)).trans s
  · rw [← image_openSegment,openSegment_eq_Ioo u]
    apply disjoint_left.mpr
    rintro _ ⟨z,d,rfl⟩ zM
    exact disjoint_left.mp m d ⟨zM,r.2.1.trans d.1.le,d.2.le.trans q.2.2⟩
  rw [← image_segment,segment_eq_Icc u.le]
  exact mem_image_of_mem g y

theorem Clear.no_mark (h : Clear K M a b) (r : x ∈ segment ℝ a b) (m : x ∈ M) :
    x = a ∨ x = b := by
  by_contra! k
  exact disjoint_left.mp h.free (mem_openSegment_of_ne_left_right k.1.symm k.2.symm r) m

theorem Clear.unmarked (h : Clear K M a b) (r : x ∈ segment ℝ a b) (k : x ≠ a) :
    Disjoint (openSegment ℝ x a) M := h.free.mono_left (initial r k)

theorem Clear.equal (h : Clear K M a b) (m : Clear K M u v)
    (r : x ∈ segment ℝ a b) (k : x ≠ a) (j : x ∈ segment ℝ u v) (z : x ≠ u)
    (l : ray x a = ray x u) : a = u :=
  same_endpoint k.symm z.symm l
    (fun t => disjoint_left.mp (m.unmarked j z) t h.left)
    (fun t => disjoint_left.mp (h.unmarked r k) t m.left)

end
end Tame.Edges

end
