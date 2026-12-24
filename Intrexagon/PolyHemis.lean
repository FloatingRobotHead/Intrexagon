module

public import Intrexagon.PolyPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

theorem half_mem {x : Plane} (a : x ∈ slab) {e : ℝ} (h : |e| = 1) : halfShell e x ∈ cube := by
  rw [cube_iff,halfShell,Prod.norm_mk,Real.norm_eq_abs,abs_mul,h,one_mul,
    abs_of_nonneg (height_nonneg a)]
  rcases le_total (1/2) ‖x‖ with t|t
  · rw [annDir_norm t a,height,max_eq_right (min_le_left _ _)]
  rw [ann_small t,norm_smul_of_nonneg zero_le_two,height_one.mpr t,
    max_eq_left ((le_div_iff₀' zero_lt_two).mp t)]

theorem height_lift {a : ℝ} {y : Plane} (b : 0 ≤ a) (t : max a ‖y‖ = 1) :
    ∃ x ∈ slab, height x = a ∧ annDir x = y := by
  obtain ⟨p,r⟩ := max_le_iff.mp t.le
  rcases max_choice a ‖y‖ with j|j
  · have u : ‖(1/2:ℝ) • y‖ ≤ 1/2 := by
      rw [norm_smul_of_nonneg (half_pos zero_lt_one).le]
      exact mul_le_of_le_one_right (half_pos zero_lt_one).le r
    exact ⟨_,u.trans (half_le_self zero_le_one),
      (height_one.mpr u).trans (t.symm.trans j),
      by rw [ann_small u,smul_smul,mul_div_cancel₀ _ two_ne_zero,one_smul]⟩
  have lo : 1/2 ≤ 1-a/2 := le_sub_comm.mpr (by
    rw [sub_half]; exact div_le_div_of_nonneg_right p zero_le_two)
  have hi := sub_le_self (1:ℝ) (div_nonneg b zero_le_two)
  obtain ⟨m,e⟩ := Square.radial_spec (y := y) lo hi (edge_iff.mpr (j.symm.trans t))
  exact ⟨_,m.trans_le hi,by rw [height,m,sub_sub_cancel,mul_div_cancel₀ _ two_ne_zero,min_eq_right p],e⟩

theorem cover_cube : cube = up '' slab ∪ down '' slab := by
  apply Subset.antisymm
  · intro z a
    rw [cube_iff,Prod.norm_def,Real.norm_eq_abs] at a
    obtain ⟨x,b,h,t⟩ := height_lift (abs_nonneg _) a
    rcases le_total 0 z.1 with m|m
    · exact Or.inl ⟨x,b,Prod.ext (by change 1 * height x = _; rw [one_mul,h,abs_of_nonneg m]) t⟩
    exact Or.inr ⟨x,b,Prod.ext (by change -1 * height x = _; rw [neg_one_mul,h,abs_of_nonpos m,neg_neg]) t⟩
  rintro _ (⟨x,b,rfl⟩|⟨x,b,rfl⟩) <;> exact half_mem b (by norm_num)

theorem cube_connected : IsPreconnected cube := by
  rw [cover_cube]
  have a := (slab_convex.isPreconnected.image _ hemispheres.a.cont)
  have b := (slab_convex.isPreconnected.image _ hemispheres.b.cont)
  have t : rim 0 ∈ edge := mem_range_self _
  exact a.union (up (rim 0)) (mem_image_of_mem up (rim_subset_slab t))
    ⟨_,rim_subset_slab t,(hemispheres.eq t).symm⟩ b

theorem cube_compact : IsCompact cube := isCompact_sphere _ _

variable {f : R3 → R3} {d g d' g' : Plane → R3}

theorem Disk.transfer (p : Disk d) (q : Disk g)
    (e : ∀ x ∈ slab, f (d x) = g x) :
    ContinuousOn f (d '' slab) ∧ Form (d '' slab) f := by
  constructor
  · have := isCompact_iff_compactSpace.mp slab_compact
    have i := (continuousOn_iff_continuous_domRestrict.mp p.cont).isClosedEmbedding
      (fun x y h => Subtype.ext (p.inj x.property y.property h))
    rw [← range_domRestrict,← image_univ]
    apply i.isEmbedding.isInducing.continuousOn_image_iff.mpr
    rw [show f ∘ slab.domRestrict d = slab.domRestrict g from funext (fun x => e _ x.property)]
    exact (continuousOn_iff_continuous_domRestrict.mp q.cont).continuousOn
  exact inverse_map (p.inverse.trans q.pl) e

theorem Pair.map_on (p : Pair d g) (q : Pair d' g') :
    ∃ f : R3 → R3, (∀ x ∈ slab, f (d x) = d' x) ∧ (∀ x ∈ slab, f (g x) = g' x) := by
  classical
  let F (y z : R3) := (∃ x ∈ slab, d x = y ∧ z = d' x) ∨ (∃ x ∈ slab, g x = y ∧ z = g' x)
  let f (y) := if t : ∃ z, F y z then t.choose else 0
  have t (y z) (a : F y z) : F y (f y) := by
    have h : ∃ z, F y z := ⟨z,a⟩
    rw [show f y = h.choose from dite_eq_left h]
    exact h.choose_spec
  refine ⟨f,fun x a => ?_,fun x a => ?_⟩
  · rcases t _ _ (show F (d x) (d' x) from Or.inl ⟨x,a,rfl,rfl⟩) with ⟨y,b,h,l⟩|⟨y,b,h,l⟩
    · exact l.trans (congrArg d' (p.a.inj b a h))
    obtain ⟨rfl,k⟩ := (p.symm.hit b a).mp h
    exact l.trans (q.eq k).symm
  rcases t _ _ (show F (g x) (g' x) from Or.inr ⟨x,a,rfl,rfl⟩) with ⟨y,b,h,l⟩|⟨y,b,h,l⟩
  · obtain ⟨rfl,k⟩ := (p.hit b a).mp h
    exact l.trans (q.eq k)
  exact l.trans (congrArg g' (p.b.inj b a h))

theorem Pair.transport (p : Pair d g) (q : Pair d' g')
    (e : ∀ x ∈ slab, f (d x) = d' x) (t : ∀ x ∈ slab, f (g x) = g' x) :
    ContinuousOn f (d '' slab ∪ g '' slab) ∧ Form (d '' slab ∪ g '' slab) f ∧
    InjOn f (d '' slab ∪ g '' slab) ∧ f '' (d '' slab ∪ g '' slab) = d' '' slab ∪ g' '' slab := by
  obtain ⟨a,h⟩ := p.a.transfer q.a e
  obtain ⟨b,l⟩ := p.b.transfer q.b t
  refine ⟨a.union_of_isClosed b p.a.compact.isClosed p.b.compact.isClosed,h.join l,?_,?_⟩
  · rintro _ (⟨x,m,rfl⟩|⟨x,m,rfl⟩) _ (⟨y,n,rfl⟩|⟨y,n,rfl⟩) k
    · rw [e _ m,e _ n] at k
      exact congrArg d (q.a.inj m n k)
    · rw [e _ m,t _ n] at k
      exact (p.hit m n).mpr ((q.hit m n).mp k)
    · rw [t _ m,e _ n] at k
      exact (p.symm.hit m n).mpr ((q.symm.hit m n).mp k)
    rw [t _ m,t _ n] at k
    exact congrArg g (q.b.inj m n k)
  rw [image_union,image_image,image_image]
  exact congrArg₂ (· ∪ ·) (image_congr fun x m => e x m) (image_congr fun x m => t x m)

end
end Tame.Poly

end
