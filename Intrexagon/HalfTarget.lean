module

public import Intrexagon.RecurringSide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def SideZero (g : ℝ → ℝ) (a b : ℝ) := ∀ u ∈ Ioo a b, g u = 0

structure Stable (J : Camera) (K : Knot) (p L t R : ℝ) : Prop
    extends ClearArc J K p L t R where
  positive : Recurs (signal J K p) L t R
  negative : Recurs (-signal J K p) L t R
  share : ∀ i ∈ Icc L R, Shares (signal J K p) t i
  lside : ∀ i < t, NonflatGap (signal J K p) i t ∨ SideZero (signal J K p) L t
  rside : ∀ i > t, NonflatGap (signal J K p) t i ∨ SideZero (signal J K p) t R
  flat_left : SideZero (signal J K p) L t → ∀ i ∈ Ico L t, Flat (signal J K p) i
  flat_right : SideZero (signal J K p) t R → ∀ i ∈ Ioc t R, Flat (signal J K p) i

variable {J : Camera} {K : Knot} {p L t R i j : ℝ} {g : ℝ → ℝ}

theorem fix_flat (g : ℝ → ℝ) (t : ℝ) {U : Set ℝ} (o : IsOpen U) :
    ∀ᶠ u in 𝓝[U] t, (∀ᶠ x in 𝓝[U] t, g x = 0) → Flat g u := by
  by_cases h : ∀ᶠ x in 𝓝[U] t, g x = 0
  · filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr h] with i m v _
    filter_upwards [eventually_nhdsWithin_iff.mp v,o.mem_nhds m] with x q w using q w
  exact Eventually.of_forall fun _ a => (h a).elim

theorem Chosen.stable (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (l : ¬ LowerFrom J K p t (𝓝[<] t)) (r : ¬ LowerFrom J K p t (𝓝[>] t)) :
    ∃ L R, Stable J K p L t R := by
  let g := signal J K p
  obtain ⟨L,R,s,sh,a,b⟩ := v.clear fail l r
    ((fix_flat g t isOpen_Iio).and ((left_near g t).and (left_near (-g) t)))
    ((fix_flat g t isOpen_Ioi).and ((right_near g t).and (right_near (-g) t)))
  have A := fun i m => (a i m).1
  have B := fun i m => (b i m).1
  refine ⟨L,R,s,⟨fun i m => (a i m).2.1,fun i m => (b i m).2.1⟩,
    ⟨fun i m => (a i m).2.2,fun i m => (b i m).2.2⟩,sh,?_,?_,?_,?_⟩
  · intro i it
    apply or_iff_not_imp_left.mpr
    intro n u hu
    have f : ∀ᶠ x in 𝓝[<] t, g x = 0 := by
      filter_upwards [Ioo_mem_nhdsLT it] with x hx
      exact by_contra fun nz => n ⟨x,hx,nz⟩
    exact (A u ⟨hu.1.le,hu.2⟩ f).self_of_nhds
  · intro i ti
    apply or_iff_not_imp_left.mpr
    intro n u hu
    have f : ∀ᶠ x in 𝓝[>] t, g x = 0 := by
      filter_upwards [Ioo_mem_nhdsGT ti] with x hx
      exact by_contra fun nz => n ⟨x,hx,nz⟩
    exact (B u ⟨hu.1,hu.2.le⟩ f).self_of_nhds
  · exact fun h i m => A i m ((eventually_mem_set.mpr (Ioo_mem_nhdsLT s.lt)).mono h)
  exact fun h i m => B i m ((eventually_mem_set.mpr (Ioo_mem_nhdsGT s.tr)).mono h)

theorem Shares.back (sh : Shares (signal J K p) t i) :
    Shares (signal J K.back (-p)) (backwards t) (backwards i) := by
  constructor
  · intro f
    have a := back_plus f
    rw [back_twice,neg_neg,back_back] at a
    exact back_plus (sh.1 a)
  intro f
  have a := back_minus f
  rw [back_twice,neg_neg,back_back] at a
  exact back_minus (sh.2 a)

theorem NonflatGap.back (h : NonflatGap (signal J K p) i j) :
    NonflatGap (signal J K.back (-p)) (backwards j) (backwards i) := by
  obtain ⟨u,⟨iu,uj⟩,nz⟩ := h
  exact ⟨backwards u,⟨sub_lt_sub_left uj _,sub_lt_sub_left iu _⟩,by rwa [back_signal]⟩

theorem SideZero.back (h : SideZero (signal J K p) i j) :
    SideZero (signal J K.back (-p)) (backwards j) (backwards i) := by
  intro u hu
  have e := h (backwards u) (by simpa only [back_back] using back_order.mapsTo_Ioo hu)
  simpa only [signal,Function.comp_apply,reverse_ray] using e

theorem ClearArc.back (s : ClearArc J K p L t R) :
    ClearArc J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨s.toTarget.back,s.v.back,fun e => s.fail (View.box_back_iff.mp e),?_,?_,?_⟩
  · obtain ⟨a,b,ea,eb⟩ := s.bounds
    exact ⟨-1-b,-1-a,by simp [backwards,eb],by simp [backwards,ea]⟩
  · intro u mi h
    apply s.right (backwards u) (reverse_ico mi)
    simpa only [back_twice,neg_neg,back_back] using h.back s.v.back
  intro u mi h
  apply s.left (backwards u) (reverse_ioc mi)
  simpa only [back_twice,neg_neg,back_back] using h.back s.v.back

theorem Flat.back (h : Flat (signal J K p) i) : Flat (signal J K.back (-p)) (backwards i) := by
  filter_upwards [(back_tendsto i).eventually h] with u z
  simpa only [signal,Function.comp_apply,reverse_ray] using z

theorem Stable.back (s : Stable J K p L t R) :
    Stable J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨s.toClearArc.back,s.positive.back,s.negative.back_neg,?_,?_,?_,?_,?_⟩
  · intro i mi
    have h := s.share (backwards i) (reverse_icc mi)
    simpa only [back_back] using h.back
  · intro i it
    rcases s.rside (backwards i) (lt_sub_comm.mp it) with n|z
    · exact Or.inl (by simpa only [back_back] using n.back)
    exact Or.inr z.back
  · intro i ti
    rcases s.lside (backwards i) (sub_lt_comm.mp ti) with n|z
    · exact Or.inl (by simpa only [back_back] using n.back)
    exact Or.inr z.back
  · intro z i mi
    have e : SideZero (signal J K p) t R := by
      simpa only [back_twice,neg_neg,back_back] using z.back
    have y := s.flat_right e (backwards i) (reverse_ico mi)
    simpa only [back_back] using y.back
  intro z i mi
  have e : SideZero (signal J K p) L t := by
    simpa only [back_twice,neg_neg,back_back] using z.back
  have y := s.flat_left e (backwards i) (reverse_ioc mi)
  simpa only [back_back] using y.back

end
end Tame.Level

end
