module

public import Intrexagon.PolyPuncture

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

variable {L : Set R3} {a : T → R3} {f d g : Plane → R3}

theorem square_span (cf : ContinuousOn f slab) (i : InjOn f slab)
    (lines : Polygonal (range (f ∘ rim))) (planes : FlatCover (f '' slab) 2)
    (e : IsClosedEmbedding a) (b : FiniteHulls (range a) 2) (l : range a ⊆ f '' slab) :
    LooseDisk id (range a) (f '' slab) := by
  obtain ⟨k,r,_⟩ := square_model
  let v : StandardDisk → R3 := f ∘ Subtype.val ∘ k
  have t : range v = f '' slab := by
    rw [show v = f ∘ Subtype.val ∘ k from rfl,range_comp,k.surjective.range_comp,Subtype.range_val]
  have w : v ∘ diskBoundary = f ∘ rim := funext (fun s => congrArg f (r s))
  have j : IsClosedEmbedding v :=
    (cf.comp_continuous k.continuous.subtype_val (fun x => (k x).property)).isClosedEmbedding
      (fun x y h => k.injective (Subtype.ext (i (k x).property (k y).property h)))
  let u := j.isEmbedding.toHomeomorph
  let z (s : T) : range v := ⟨a s,t.symm ▸ l (mem_range_self s)⟩
  let γ := u.symm ∘ z
  have cv : Continuous γ := u.symm.continuous.comp (e.continuous.subtype_mk _)
  have ez (s) : (u (γ s)).val = a s := congrArg Subtype.val (u.apply_symm_apply (z s))
  have iz : Injective γ := by
    intro x y h
    apply e.injective
    rw [← ez x,← ez y,h]
  exact loose_of_marked j (cv.isClosedEmbedding iz) (t.symm ▸ planes)
    (by rw [w]; exact lines.hulls.flat_cover) (funext ez) (fun z _ => by rw [← t]; exact mem_range_self _) b

theorem Disk.misses (p : Disk d) (j : IsClosedEmbedding a) :
    ∃ x ∈ inner, d x ∉ range a := by
  by_contra! k
  let f := rim ∘ invFun a ∘ d
  have t : ContinuousOn (invFun a) (range a) := by
    rw [← image_univ]
    exact inverse_cont isCompact_univ j.continuous.continuousOn j.injective.injOn
      (fun x _ => leftInverse_invFun j.injective x)
  have c : ContinuousOn f inner :=
    rim_cont.comp_continuousOn (t.comp (p.cont.mono inner_slab) (fun _ m => k _ m))
  have i : InjOn f inner := by
    intro x m y n h
    obtain ⟨u,l⟩ := k x m
    obtain ⟨v,r⟩ := k y n
    change rim (invFun a (d x)) = rim (invFun a (d y)) at h
    rw [← l,← r,leftInverse_invFun j.injective u,leftInverse_invFun j.injective v] at h
    rw [rim_inj h] at l
    exact p.inj (inner_slab m) (inner_slab n) (l.symm.trans r)
  have q := plane_interior (isOpen_ball.mem_nhds zero_inner) c i
  have z : Continuous (fun t : ℝ => t • f 0) := continuous_id.smul continuous_const
  obtain ⟨s,r,_,_,e⟩ := ((frequently_gt_nhds (1:ℝ)).and_eventually
    ((z.tendsto 1).eventually (show f '' inner ∈ 𝓝 ((1:ℝ) • f 0) by simpa))).exists
  have h (x) : ‖f x‖ = 1 := rim_norm _
  have b := congrArg norm e
  rw [h,norm_smul_of_nonneg (by linarith : 0 ≤ s),h,mul_one] at b
  exact r.ne b

theorem Pair.hole (p : Pair d g) (c : IsClosed L) {u : Plane} (m : u ∈ inner) (a : d u ∉ L) :
    ∃ h : Hole, h.u = u ∧ ∀ y ∈ slab, d y ∈ L → y ∉ ball u h.r := by
  have z := p.a.cont.continuousAt (slab_nhds m)
  obtain ⟨δ,b,q⟩ := Metric.mem_nhds_iff.mp
    (z.preimage_mem_nhds (c.isOpen_compl.mem_nhds a))
  obtain ⟨r,l,t⟩ := exists_between (lt_min b (sub_pos.mpr (inner_iff.mp m)))
  refine ⟨⟨u,r,l,by linarith [lt_min_iff.mp t |>.2]⟩,rfl,fun y _ n k => ?_⟩
  exact q (ball_subset_ball (lt_min_iff.mp t).1.le k) n

theorem Pair.loose (p : Pair d g) (j : IsClosedEmbedding a) (b : FiniteHulls (range a) 2)
    (l : range a ⊆ d '' slab ∪ g '' slab) {u : Plane} (m : u ∈ inner) (a' : d u ∉ range a) :
    LooseDisk id (range a) ((d '' slab ∪ g '' slab) \ {d u}) := by
  obtain ⟨h,rfl,q⟩ := p.hole j.isClosed_range m a'
  have i := h.inside p
  have s : range a ⊆ h.blend d g '' slab := by
    intro x k
    apply h.large p
    rcases l k with ⟨y,t,rfl⟩|v
    · exact Or.inl ⟨y,⟨t,q y t k⟩,rfl⟩
    exact Or.inr v
  obtain ⟨f,c,e,w,r,t⟩ := square_span (h.cont p) (h.inj p) (h.boundary p)
    (p.planes.mono (i.trans sdiff_subset)) j b s
  exact ⟨f,c,e,w,r,fun y k => i (t y k)⟩

end
end Tame.Poly

end
