module

public import Intrexagon.EdgeDirections

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K : Set R3} {x y z u v a b p : R3}

structure Elbow (K : Set R3) (x a b : R3) : Prop where
  left : a ≠ x
  right : b ≠ x
  apart : ray x a ≠ ray x b
  l : segment ℝ x a ⊆ K
  r : segment ℝ x b ⊆ K
  cover : segment ℝ x a ∪ segment ℝ x b ∈ 𝓝[K] x

theorem Elbow.two (e : Elbow K x a b) : ways K x = {ray x a,ray x b} := by
  apply Subset.antisymm
  · rintro _ ⟨y,h,l,rfl⟩
    obtain ⟨U,m,t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e.cover
    obtain ⟨z,i,j,n⟩ := point_near h m
    rw [← ray_eq i n]
    exact (t ⟨j,l i⟩).imp (fun k => ray_eq k n) (fun k => ray_eq k n)
  rintro v (rfl|k)
  · exact ⟨a,e.left,e.l,rfl⟩
  exact ⟨b,e.right,e.r,(show v = ray x b from k).symm⟩

variable {f : ℝ → R3}

theorem straight_side (c : Continuous f) (w : PL.Pieces f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, f (t*r) = f 0 + t • (f r - f 0) := by
  let U := closedBall (0:ℝ) 1
  obtain ⟨A,a,k⟩ := w U (isCompact_closedBall _ _)
  have z : U ∈ 𝓝 (0:ℝ) := closedBall_mem_nhds _ one_pos
  obtain ⟨δ,d,p⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem z (Poly.active c.continuousOn (mem_of_mem_nhds z) a))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds d)] with r m j t i
  have h : 0 < r := m
  have b : r < δ := j
  rcases i.1.eq_or_lt with l|l
  · rw [← l,zero_mul,zero_smul,add_zero]
  let F (s : ℝ) := s⁻¹ • (f (s*r)-f 0)
  let B := Ioc (0:ℝ) 1
  have o : ContinuousOn F B :=
    ((show ContinuousOn (id : ℝ → ℝ) B from continuousOn_id).inv₀ (fun _ x => x.1.ne')).smul
      ((c.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn
  have q : F '' B ⊆ (fun a : ℝ →ᵃ[ℝ] R3 => a.linear r) '' A := by
    rintro _ ⟨s,u,rfl⟩
    have g : s*r ∈ closedBall (0:ℝ) δ := by
      rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg (mul_nonneg u.1.le h.le)]
      exact (mul_le_of_le_one_left h.le u.2).trans b.le
    obtain ⟨a,v,t⟩ := k _ (p g).1
    have e : f 0 = a 0 := (p g).2 a v (p g).1 t
    have y : a (s*r) = s • a.linear r + a 0 := by
      rw [show a (s*r) = a.linear (s*r) + a 0 from congrFun a.decomp _,← smul_eq_mul,map_smul]
    exact ⟨a,v,by unfold F; rw [t,y,e,add_sub_cancel_right,inv_smul_smul₀ u.1.ne']⟩
  have e : F t = F 1 := finite_connected (isPreconnected_Ioc.image F o) ((a.image _).subset q)
    (mem_image_of_mem F ⟨l,i.2⟩) (mem_image_of_mem F ⟨one_pos,le_rfl⟩)
  have r := congrArg (fun z : R3 => t • z) e
  simp only [F,inv_one,one_mul,one_smul,smul_inv_smul₀ l.ne'] at r
  exact eq_add_of_sub_eq' r

theorem straight_image {r : ℝ} (p : 0 < r)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f (t*r) = f 0 + t • (f r - f 0)) :
    f '' Icc 0 r = segment ℝ (f 0) (f r) := by
  rw [segment_eq_image']
  apply Subset.antisymm
  · rintro _ ⟨s,m,rfl⟩
    refine ⟨s/r,⟨div_nonneg m.1 p.le,(div_le_one p).mpr m.2⟩,?_⟩
    dsimp only
    rw [← h _ ⟨div_nonneg m.1 p.le,(div_le_one p).mpr m.2⟩,div_mul_cancel₀ _ p.ne']
  rintro _ ⟨s,m,rfl⟩
  exact ⟨s*r,⟨mul_nonneg m.1 p.le,mul_le_of_le_one_left p.le m.2⟩,h s m⟩

theorem elbow_of_param (c : Continuous f) (i : Injective f) (w : PL.Pieces f) (m : f 0 = x)
    (l : ∀ᶠ s in 𝓝 0, f s ∈ K)
    (g : ∀ U ∈ 𝓝 (0:ℝ), f '' U ∈ 𝓝[K] x) : ∃ a b, Elbow K x a b := by
  have k : PL.Pieces (fun t : ℝ => f (-t)) :=
    w.comp (PL.Pieces.single (-(AffineMap.id ℝ ℝ))) continuous_neg
  obtain ⟨δ,d,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp l
  have j0 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have j1 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Iio δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds d)
  obtain ⟨r,h,j,a,b⟩ := (j0.and (j1.and
      ((straight_side c w).and (straight_side (c.comp continuous_neg) k)))).exists
  have p : 0 < r := h
  have t : r < δ := j
  let B := Icc (-r) r
  have sub : f '' B ⊆ K := by
    rintro _ ⟨z,m,rfl⟩
    exact u (by rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]; constructor <;> linarith [m.1,m.2])
  have q := straight_image p a
  have s := straight_image (f := fun t => f (-t)) p b
  simp only [neg_zero] at s
  have eq : f '' B = segment ℝ x (f r) ∪ segment ℝ x (f (-r)) := by
    rw [← m,← q,← s]
    ext z
    simp only [mem_union,mem_image,B,mem_Icc]
    constructor
    · rintro ⟨v,⟨y,b⟩,rfl⟩
      rcases le_total 0 v with e|e
      · exact Or.inl ⟨v,⟨e,b⟩,rfl⟩
      exact Or.inr ⟨-v,⟨by linarith,by linarith⟩,by rw [neg_neg]⟩
    rintro (⟨v,⟨y,b⟩,rfl⟩|⟨v,⟨y,b⟩,rfl⟩)
    · exact ⟨v,⟨by linarith,b⟩,rfl⟩
    exact ⟨-v,⟨by linarith,by linarith⟩,rfl⟩
  rw [eq] at sub
  have n : f r ≠ x := m ▸ i.ne p.ne'
  have z : f (-r) ≠ x := m ▸ i.ne (neg_ne_zero.mpr p.ne')
  refine ⟨_,_,n,z,?_,subset_union_left.trans sub,subset_union_right.trans sub,
    eq ▸ g B (Icc_mem_nhds (by linarith) p)⟩
  intro e
  apply (show r ≠ -r by linarith)
  apply i
  apply same_endpoint n z e
  · intro v
    rw [← m] at v
    obtain ⟨l,k,w⟩ := s.symm ▸ (openSegment_subset_segment ℝ _ _ v)
    have t : -l = r := i w
    linarith [k.1]
  intro v
  rw [← m] at v
  obtain ⟨l,k,w⟩ := q.symm ▸ (openSegment_subset_segment ℝ _ _ v)
  have t := i w
  linarith [k.1]

end
end Tame.Edges

end
