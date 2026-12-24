module

public import ArmUnique

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space}

theorem SectionInterval.turn (sj : SectionInterval K P J) (hp : IsClosed P) {x : ℝ}
    (off : K.curve x ∉ J) :
    let B := Icc x (x+1) ∩ K.curve ⁻¹' J
    IsCompact B ∧ IsPreconnected B ∧ K.curve '' B = J := by
  have sub : J ⊆ range K.curve := by
    rw [sj.choose_spec.2.1]
    exact image_subset_range _ _
  have conn : IsPreconnected J := by
    rw [sj.choose_spec.2.2.1]
    exact isPreconnected_connectedComponentIn
  exact ⟨isCompact_Icc.inter_right ((sj.isClosed hp).preimage K.continuous),
    K.connected_turn (sj.isClosed hp) conn sub off,turn_image K sub x⟩

theorem SectionInterval.in_turn (sj : SectionInterval K P J) (hp : IsClosed P)
    {x s y : ℝ} (off : K.curve x ∉ J) (hs : K.curve s ∈ J) (hy : K.curve y ∈ J)
    (sx : s ∈ Ioo x (x+1)) (yx : y ∈ Ioo x (x+1)) :
    ∀ u ∈ uIcc s y, K.curve u ∈ J := by
  have sub := (sj.turn hp off).2.1.ordConnected.uIcc_subset
    (show s ∈ _ from ⟨Ioo_subset_Icc_self sx,hs⟩) (show y ∈ _ from ⟨Ioo_subset_Icc_self yx,hy⟩)
  exact fun _ h => (sub h).2

theorem ArmEnd.exterior_left {a x : ℝ} {I : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : ArmEnd K H d I false) (ha : K.curve a ∈ I) (xa : x < a)
    (outside : ∀ s ∈ Ioo x a, K.curve s ∉ I) : ∃ᶠ s in 𝓝 a, s ∈ Ioo x a ∧ d < H (K.curve s) := by
  intro no
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨s,low,sa⟩ := exists_between
    (max_lt (max_lt la xa) (show a-1 < a by linarith))
  obtain ⟨⟨ls,xs⟩,as'⟩ := (show (l < s ∧ x < s) ∧ a-1 < s by
    simpa only [max_lt_iff] using low)
  obtain ⟨q,sq,qa⟩ := exists_between sa
  obtain ⟨t,ht,pos⟩ := (h s q a ⟨sq,qa,by linarith⟩ (outside _ ⟨xs,sa⟩) ha).1
  rw [uIoo_of_lt sa] at ht
  exact sub (show t ∈ Ioo l r from ⟨ls.trans ht.1,ht.2.trans ar⟩) ⟨⟨xs.trans ht.1,ht.2⟩,pos⟩

theorem ArmEnd.exterior_right {b x : ℝ} {I : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : ArmEnd K H d I true) (hb : K.curve b ∈ I) (bx : b < x)
    (outside : ∀ s ∈ Ioo b x, K.curve s ∉ I) : ∃ᶠ s in 𝓝 b, s ∈ Ioo b x ∧ d < H (K.curve s) := by
  intro no
  obtain ⟨l,r,⟨lb,br⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨s,bs,high⟩ := exists_between
    (lt_min (lt_min br bx) (show b < b+1 by linarith))
  obtain ⟨⟨sr,sx⟩,sb⟩ := (show (s < r ∧ s < x) ∧ s < b+1 by
    simpa only [lt_min_iff] using high)
  obtain ⟨q,bq,qs⟩ := exists_between bs
  obtain ⟨t,ht,pos⟩ := (h s q b ⟨bq,qs,sb⟩ (outside _ ⟨bs,sx⟩) hb).1
  rw [uIoo_of_gt bs] at ht
  exact sub (show t ∈ Ioo l r from ⟨lb.trans ht.1,ht.2.trans sr⟩) ⟨⟨ht.1,ht.2.trans sx⟩,pos⟩

theorem SectionInterval.cuts (sj : SectionInterval K P J) (hp : IsClosed P)
    {x : ℝ} (off : K.curve x ∉ J)
    {H G : Space →ₗ[ℝ] ℝ} {d e : ℝ} (first : ArmEnd K H d J false) (last : ArmEnd K G e J true) :
    ∃ a b, x < a ∧ a < b ∧ b < x+1 ∧ J = K.curve '' Icc a b ∧
      (∃ᶠ s in 𝓝 a, s ∈ Ioo x a ∧ d < H (K.curve s)) ∧
      (∃ᶠ s in 𝓝 b, s ∈ Ioo b (x+1) ∧ e < G (K.curve s)) := by
  let B := Icc x (x+1) ∩ K.curve ⁻¹' J
  obtain ⟨compact,conn,im⟩ := sj.turn hp off
  have non : ¬ J.Subsingleton := sj.choose_spec.2.2.2
  rw [← im] at non
  have many : ¬ B.Subsingleton := fun h => non (h.image _)
  obtain ⟨s,hs,t,ht,ne⟩ := not_subsingleton_iff.mp many
  obtain ⟨a,ha,lo⟩ := compact.exists_isLeast ⟨s,hs⟩
  obtain ⟨b,hb,up⟩ := compact.exists_isGreatest ⟨t,ht⟩
  have ab : a < b := (lo hb).lt_of_ne fun e => ne
    (le_antisymm (((up hs).trans_eq e.symm).trans (lo ht))
      (((up ht).trans_eq e.symm).trans (lo hs)))
  have xa : x < a := ha.1.1.lt_of_ne fun eq => off (eq.symm ▸ (show K.curve a ∈ J from ha.2))
  have bx : b < x+1 := hb.1.2.lt_of_ne fun eq => by
    have on : K.curve b ∈ J := hb.2
    rw [eq,K.periodic] at on
    exact off on
  have band : B = Icc a b :=
    Subset.antisymm (fun _ h => ⟨lo h,up h⟩) (conn.ordConnected.out ha hb)
  refine ⟨a,b,xa,ab,bx,im.symm.trans (congrArg (K.curve '' ·) band),?_,?_⟩
  · exact first.exterior_left ha.2 xa fun y h hy =>
      h.2.not_ge (lo ⟨⟨h.1.le,h.2.le.trans ha.1.2⟩,hy⟩)
  exact last.exterior_right hb.2 bx fun y h hy =>
    h.1.not_ge (up ⟨⟨hb.1.1.trans h.1.le,h.2.le⟩,hy⟩)

end Tame.Ray.Box

end
