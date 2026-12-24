module

public import Intrexagon.HalfAccumulation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

inductive Mode where
  | straight
  | plane

def Setting (J : Camera) (K : Knot) (t : ℝ) (C : Set ℝ) (m : Mode) : Prop :=
  Family J K t C ∧ match m with
    | .straight => Parallel J K C ∧ ∃ a b : ℝ, a < b ∧ C = Icc a b
    | .plane => View.ViewSet K (Ioo t (t+1)) C

def UseLevel (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  m = .straight → Lateral J K p ∧ Frozen J K p

structure Regular (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  v : Chosen J K p t
  avoid : Avoid J K p t
  rev : Avoid J K.back (-p) (backwards t)
  multi : UseLevel J K p m
  other : UseLevel J K.back (-p) m

variable {J : Camera} {K : Knot} {p t a b : ℝ} {C : Set ℝ} {m : Mode}

theorem Regular.avoid_self (r : Regular J K p t m) : Avoid J K p p := by
  have same : J.Y (K.curve t) = J.Y (K.curve p) := by
    simpa [signal,ray,sub_eq_zero] using r.v.zero
  simpa only [Avoid,traceLine,Function.comp_apply,same] using r.avoid

theorem residual_interval (ab : a < b) :
    Tendsto (Subtype.val : Icc a b → ℝ) (residual (Icc a b)) (residual ℝ) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro S ⟨op,dense⟩
  apply residual_of_dense_open (op.preimage continuous_subtype_val)
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨u,um⟩
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
  have cu : u.val ∈ closure (Ioo a b) := by rw [closure_Ioo ab.ne]; exact u.property
  have hit := mem_closure_iff.mp cu V hv um
  obtain ⟨x,⟨xv,xm⟩,xs⟩ := dense.inter_open_nonempty _ (hv.inter isOpen_Ioo) hit
  exact ⟨⟨x,Ioo_subset_Icc_self xm⟩,xv,xs⟩

theorem Setting.select (s : Setting J K t C m) :
    ∀ᶠ q : C in residual C, Chosen J K q t → Regular J K q t m := by
  have ready : ∀ᶠ q : C in residual C, m = .straight →
      Frozen J K q ∧ Frozen J K.back (-q.val) := by
    cases m with
    | plane => exact Eventually.of_forall fun _ e => by contradiction
    | straight =>
      obtain ⟨a,b,ab,rfl⟩ := s.2.2
      let e := Homeomorph.neg ℝ
      have other : ∀ᶠ p in residual ℝ, Frozen J K.back (-p) :=
        (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually (frozen J K.back)
      exact ((residual_interval ab).eventually ((frozen J K).and other)).mono fun _ h _ => h
  filter_upwards [ready,s.1.avoid] with q r d v
  refine ⟨v,d,d.back,?_,?_⟩
  · intro eq
    subst m
    exact ⟨lateral v (s.2.1 q q.property),(r rfl).1⟩
  intro eq
  subst m
  refine ⟨lateral v.back ?_,(r rfl).2⟩
  have e : Tendsto Neg.neg (𝓝 (-q.val)) (𝓝 q.val) := by
    simpa using continuous_neg.tendsto (-q.val)
  filter_upwards [e.eventually (s.2.1 q q.property)] with i hi
  simpa [ray,Knot.back] using hi

theorem Regular.back (r : Regular J K p t m) :
    Regular J K.back (-p) (backwards t) m := by
  refine ⟨r.v.back,r.rev,?_,r.other,?_⟩
  · rw [back_twice,neg_neg,back_back]
    exact r.avoid
  rw [back_twice,neg_neg]
  exact r.multi

end
end Tame.Level

end
