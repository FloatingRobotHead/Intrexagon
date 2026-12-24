module

public import Intrexagon.HighChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Missing (D : ℝ → ℝ → Prop) (L t R : ℝ) : Prop :=
  ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, ¬ D i j

structure OrderedSides (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t R : ℝ) : Prop
    extends Target J K p L t R where
  share : ∀ i ∈ Icc L R, Shares (signal J K p) t i
  noB : Missing (StraddleB J K p m) L t R
  left : ∀ i ∈ Ico L t, proj J K p i = proj J K p t → alt J K p i < alt J K p t
  right : ∀ i ∈ Ioc t R, proj J K p i = proj J K p t →
    alt J K p t < alt J K p i ∨
      (alt J K p i < alt J K p t ∧ Flat (signal J K p) i ∧ t ∉ bothSet (signal J K p))

variable {J : Camera} {K : Knot} {p L t R l r : ℝ} {m : Mode} {D : ℝ → ℝ → Prop}

theorem missing_of_not_across (h : ¬ Across t D) :
    ∃ a < t, ∃ b > t, ∀ i ∈ Ioo a t, ∀ j ∈ Ioo t b, ¬ D i j := by
  unfold Across at h
  push Not at h
  exact h

theorem Chosen.orderedSides (v : Chosen J K p t)
    (l : ¬ UpperFrom J K p t (𝓝[<] t)) (r : ¬ LowerFrom J K p t (𝓝[>] t))
    (n : ¬ Across t (StraddleB J K p m)) :
    ∃ L R, OrderedSides J K p m L t R := by
  obtain ⟨a,at',b,tb,z⟩ := missing_of_not_across n
  obtain ⟨L,R,s,sh,A,B⟩ := v.target ((not_frequently.mp l).and
    (show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo a t from Ioo_mem_nhdsLT at')) ((not_frequently.mp r).and
    (show ∀ᶠ i in 𝓝[>] t, i ∈ Ioo t b from Ioo_mem_nhdsGT tb))
  refine ⟨L,R,s,sh,fun i hi j hj => z i (A i hi).2 j (B j hj).2,?_,?_⟩
  · intro i hi eq
    have m := v.mate (s.live _ ⟨hi.1,hi.2.le.trans s.tr.le⟩) eq
    exact (s.diff_alt v.faithful hi.1 hi.2 s.tr.le eq).lt_or_gt.resolve_right
      fun up => (A i hi).1 ⟨_,by rw [← on_alt v.mark]; exact up,m⟩
  intro i hi eq
  rcases (s.diff_alt v.faithful s.lt.le hi.1 hi.2 eq.symm).lt_or_gt with up|lo
  · exact Or.inl up
  have im : i ∈ Icc L R := ⟨s.lt.le.trans hi.1.le,hi.2⟩
  have site := v.mate (s.live _ im) eq
  have nfull : ¬ Full (signal J K p) i t :=
    fun f => (B i hi).1 ⟨⟨_,by rw [← on_alt v.mark]; exact lo,site⟩,f⟩
  exact Or.inr ⟨lo,by_contra fun e => nfull ((sh i im).full e),
    fun e => nfull (full_of_both e)⟩

theorem Stable.shrink (s : Stable J K p L t R) (ll : L ≤ l) (lt : l < t)
    (tr : t < r) (rr : r ≤ R) (rat : ∃ a b : ℚ, l = (a:ℝ) ∧ r = (b:ℝ)) : Stable J K p l t r := by
  have sub := Icc_subset_Icc ll rr
  exact ⟨⟨⟨lt,tr,rr.trans_lt s.rp,s.pl.trans_le (by gcongr),fun i h => s.live _ (sub h)⟩,s.v,
    s.fail,rat,fun i h => s.left i ⟨ll.trans h.1,h.2⟩,fun i h => s.right i ⟨h.1,h.2.trans rr⟩⟩,
    s.positive.shrink ll rr,s.negative.shrink ll rr,fun i h => s.share _ (sub h),
    fun x h => (s.lside x h).imp_right fun z i hi => z i ⟨ll.trans_lt hi.1,hi.2⟩,
    fun x h => (s.rside x h).imp_right fun z i hi => z i ⟨hi.1,hi.2.trans_le rr⟩,
    fun z i hi => s.flat_left ((s.lside l lt).resolve_left fun ⟨x,m,n⟩ => n (z x m))
      i ⟨ll.trans hi.1,hi.2⟩,
    fun z i hi => s.flat_right ((s.rside r tr).resolve_left fun ⟨x,m,n⟩ => n (z x m))
      i ⟨hi.1,hi.2.trans rr⟩⟩

theorem Stable.without (s : Stable J K p L t R) (f : ¬ Across t (StraddleF J K p m))
    (b : ¬ Across t (StraddleB J K p m)) :
    ∃ l r, Stable J K p l t r ∧ Missing (StraddleF J K p m) l t r ∧
      Missing (StraddleB J K p m) l t r := by
  obtain ⟨a,at',c,tc,F⟩ := missing_of_not_across f
  obtain ⟨u,ut,v,tv,B⟩ := missing_of_not_across b
  obtain ⟨l,ml,lt⟩ := exists_rat_btwn (max_lt s.lt (max_lt at' ut))
  obtain ⟨r,tr,rm⟩ := exists_rat_btwn (lt_min s.tr (lt_min tc tv))
  obtain ⟨ll,al,ul⟩ := (max_lt_iff.mp ml).imp_right max_lt_iff.mp
  obtain ⟨rr,rc,rv⟩ := (lt_min_iff.mp rm).imp_right lt_min_iff.mp
  exact ⟨l,r,s.shrink ll.le lt tr rr.le ⟨l,r,rfl,rfl⟩,
    fun i hi j hj => F _ ⟨al.trans_le hi.1,hi.2⟩ _ ⟨hj.1,hj.2.trans_lt rc⟩,
    fun i hi j hj => B _ ⟨ul.trans_le hi.1,hi.2⟩ _ ⟨hj.1,hj.2.trans_lt rv⟩⟩

end
end Tame.Level

end
