module

public import Intrexagon.ShaveTrim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T U D W : Set Space} {a b u v t l r : ℝ}
variable {O V X Y Z : Set Space} {d e f g : Plane → R3}

structure Fence (K : Knot) (W : Set Space) : Prop where
  closed : IsClosed W
  finite : (W ∩ range K.curve).Finite

theorem Fence.join (p : Fence K S) (q : Fence K W) : Fence K (S ∪ W) :=
  ⟨p.closed.union q.closed,by rw [union_inter_distrib_right]; exact p.finite.union q.finite⟩

theorem Fence.missing (p : Fence K S) (l r : ℝ) :
    (K.curve '' Icc l r \ Sᶜ).Finite := by
  apply p.finite.subset
  rintro _ ⟨⟨t,_,rfl⟩,n⟩
  exact ⟨not_not.mp n,mem_range_self _⟩

theorem links_fence (p : Links K H S a b) : Fence K S := by
  refine ⟨(Links.compact p).isClosed,?_⟩
  apply ((finite_singleton (K.curve b)).insert (K.curve a)).subset
  exact fun _ m => Links.hit p m.1 m.2

theorem dividing_fixed (z : Fence K W) (p : ∀ t, BoxAt K t) (h : PL.Made H) (s : Links K H S a b)
    (i : a < l) (j : l < r) (k : r < b) (m : b < a+1) :
    ∃ v ∈ Ioo l r, ∃ (J : Space ≃ₜ R3) (A B D : Plane → R3), PL.Made J ∧ EqOn J H S ∧ EqOn J H W ∧
      Slice (J '' range K.curve) (J '' S) (J (K.curve a)) (J (K.curve b)) (J (K.curve v)) A B D := by
  obtain ⟨t,h0,h1⟩ := exists_between (sub_lt_iff_lt_add.mpr m)
  obtain ⟨u,hu,v,hv,J,T,hj,eq,_,g⟩ := following p h h1 i.le j (k.trans (sub_lt_iff_lt_add.mp h0)) isOpen_univ
    (subset_univ _) ((links_fence s).join z).closed.isOpen_compl (((links_fence s).join z).missing t r)
  rw [compl_compl] at eq
  have protect := eq.mono (show W ⊆ S ∪ W from subset_union_right)
  have eq := eq.mono (show S ⊆ S ∪ W from subset_union_left)
  have w := Links.agree s eq
  have va := i.trans hv.1
  have vb := hv.2.trans k
  have bu : b < u+1 := sub_lt_iff_lt_add.mp (h0.trans hu.1)
  have g' : Links K J T v (u+1) := by unfold Links; rw [K.periodic]; exact Through.symm g
  obtain ⟨dis,F,d,ne⟩ := Links.interlace w g' va vb bu (add_lt_add_left hu.2 1)
  rw [K.periodic] at ne
  obtain ⟨A,B,D,z⟩ := slice (cyclic K J) ((Ray.knot_compact K).image J.continuous).isClosed w g dis ⟨F,d,ne.symm⟩
  exact ⟨v,hv,J,A,B,D,hj,eq,protect,z⟩

theorem Sector.sleeve_fixed (z : Fence K D) (s : Sector K H S O a b) (p : ∀ t, BoxAt K t)
    (o : IsOpen V) (m : K.curve '' Icc a b ⊆ V)
    (x : X ∈ 𝓝 (K.curve a)) (y : Y ∈ 𝓝 (K.curve b)) :
    ∃ (J : Space ≃ₜ R3), ∃ d f W, PL.Made J ∧ EqOn J H S ∧ EqOn J H D ∧
      Sleeve (J '' range K.curve) (J '' S) (J '' O) (J (K.curve a)) (J (K.curve b)) d f W ∧
      panel d ⊆ J '' X ∧ panel f ⊆ J '' Y ∧ shell d f W ⊆ J '' V := by
  obtain ⟨L,R,i,j,k,l,n⟩ := t2_separation (Ray.knot_distinct K s.lt s.short)
  let A := L ∩ interior X
  let B := R ∩ interior Y
  let Z := V ∩ (Oᶜ ∪ (A ∪ B))
  have t : IsOpen A := i.inter isOpen_interior
  have u : IsOpen B := j.inter isOpen_interior
  have w : IsOpen Z := o.inter (s.closed.isOpen_compl.union (t.union u))
  have r : K.curve a ∈ A := ⟨k,mem_interior_iff_mem_nhds.mpr x⟩
  have q : K.curve b ∈ B := ⟨l,mem_interior_iff_mem_nhds.mpr y⟩
  have h : K.curve '' Icc a b ⊆ Z := by
    rintro _ ⟨z,d,rfl⟩
    refine ⟨m ⟨_,d,rfl⟩,?_⟩
    rcases d.1.eq_or_lt with e|e
    · rw [← e]; exact Or.inr (Or.inl r)
    rcases d.2.eq_or_lt with f|f
    · rw [f]; exact Or.inr (Or.inr q)
    exact Or.inl (s.inside (show z ∈ Ioo a b from ⟨e,f⟩))
  have dis : Disjoint A B := n.mono inter_subset_left inter_subset_left
  have cover : Z ∩ O ⊆ A ∪ B := fun _ h => h.1.2.resolve_left (fun a => a h.2)
  obtain ⟨U,d,e,f,g,op,sub,arc,P,Q,ports⟩ := s.ports t u dis cover w h r q

  obtain ⟨l,la,xi⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (K.continuous.continuousAt (t.mem_nhds r)))
  obtain ⟨r,br,yi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (K.continuous.continuousAt (u.mem_nhds q)))
  obtain ⟨L,left,l0⟩ := exists_between (max_lt la (sub_lt_iff_lt_add.mpr s.short))
  have bl : b < L+1 := sub_lt_iff_lt_add.mp ((max_lt_iff.mp left).2)
  obtain ⟨R,r0,k⟩ := exists_between (lt_min br bl)
  have fence := (links_fence s.link).join z
  obtain ⟨m,⟨lm,ma⟩,n,⟨bn,nr⟩,J,T,made,eq,into,link⟩ := following p s.made l0 s.lt.le r0
    (lt_min_iff.mp k).2 op arc fence.closed.isOpen_compl (fence.missing _ _)
  rw [compl_compl] at eq
  have fix := eq.mono (show S ⊆ S ∪ D from subset_union_left)
  have off {t : ℝ} (l : b < t) (r : t < a+1) : K.curve t ∈ O ∧ K.curve t ∉ S :=
    ⟨s.outside (show t ∈ Icc b (a+1) from ⟨l.le,r.le⟩),
      Links.avoid s.link (s.lt.trans l) r l.ne' s.lt s.short⟩
  have qm := off (bl.trans (add_lt_add_left lm 1)) (add_lt_add_left ma 1)
  have qn := off bn (nr.trans ((lt_min_iff.mp k).2.trans (add_lt_add_left l0 1)))
  rw [K.periodic m] at qm
  have miss := link.missing (mt J.injective.mem_set_image.mp qm.2) (mt J.injective.mem_set_image.mp qn.2)
  rw [inter_comm] at miss
  have meet : J '' S ∩ J '' U ⊆ face d ∪ face f := by
    rw [← image_inter J.injective,(fix.mono inter_subset_left).image_eq,image_inter H.injective]
    exact ports
  obtain ⟨d',f',W,wall,first,last,small⟩ := (s.windows J t u dis cover).build (cyclic K J)
    ((Ray.knot_compact K).image J.continuous).isClosed (Links.agree s.link fix) link miss
    (J.isOpenMap _ op) (image_mono into) (J.isOpenMap _ w) (image_mono sub)
    (Port.rechart P s.link fix) (Port.rechart Q (Through.symm s.link) fix) meet
    ⟨mem_image_of_mem J (xi ⟨(max_lt_iff.mp left).1.trans lm,ma⟩),mem_image_of_mem J qm.1⟩
    ⟨mem_image_of_mem J (yi ⟨bn,nr.trans (lt_min_iff.mp k).1⟩),mem_image_of_mem J qn.1⟩
  exact ⟨J,d',f',W,made,fix,eq.mono subset_union_right,wall,
    first.trans (image_mono (inter_subset_right.trans interior_subset)),
    last.trans (image_mono (inter_subset_right.trans interior_subset)),small.trans (image_mono inter_subset_left)⟩

end
end Tame.View

end
