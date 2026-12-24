module

public import Intrexagon.TwinsSetup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j u k x q L l r R h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ} {T P Q : Set ℝ}
open Flow

theorem Twins.avoid_center (w : Twins J K p m L l t r R)
    (one : t ∈ bothSet (signal J K p)) (ma : a ∈ Icc L l ∪ Icc r R) :
    ¬ Bond J K p a t := by
  intro b
  have c : CompletePair J K p m a t :=
    Or.inr ⟨Or.inl (chosen_zero w.st.v),by
      rw [chosen_zero w.st.v,level_zero]
      exact full_of_both one⟩
  have n := c.hard b w.st.v
  exact ma.elim (fun x => w.st.left _ ⟨x.1,x.2.trans_lt w.lt⟩ n)
    (fun x => w.st.right _ ⟨w.tr.trans_le x.1,x.2⟩ n)

theorem Twins.left_group (w : Twins J K p m L l t r R)
    (sub : T ⊆ Ioo l t) (con : IsPreconnected T)
    (sg : Signed m k) (y : ∀ i ∈ T, ordinate J K p i = k)
    (one : k = 0 → t ∈ bothSet (signal J K p)) :
    ∃ s, MissingSign J K p k s T (Icc L l ∪ Icc r R) := by
  have z (i) (mi : i ∈ T) : level J K p k i = 0 :=
    (w.st.live i ⟨(w.ll.trans (sub mi).1).le,((sub mi).2.trans w.st.tr).le⟩).level_iff.mpr (y _ mi)
  have choose : ∃ s, ∀ i ∈ T, Initial (orients s (level J K p k)) i r := by
    rcases level_initial con z (fun _ mi => w.gap (sub mi) one) with a|a
    · exact ⟨true,a⟩
    exact ⟨false,a⟩
  obtain ⟨s,a⟩ := choose
  exact ⟨s,fun _ mi _ => w.test (sub mi) sg (y _ mi) one (a _ mi)⟩

theorem both_turn (z : t ∈ bothSet (signal J K p)) :
    backwards t ∈ bothSet (signal J K.back (-p)) :=
  ⟨by rw [back_signal,z.1],back_plus z.2.1,back_minus z.2.2⟩

theorem Twins.right_group (w : Twins J K p m L l t r R)
    (sub : T ⊆ Ioo t r) (con : IsPreconnected T)
    (sg : Signed m k) (y : ∀ i ∈ T, ordinate J K p i = k)
    (one : k = 0 → t ∈ bothSet (signal J K p)) :
    ∃ s, MissingSign J K p k s T (Icc L l ∪ Icc r R) := by
  have v : backwards '' T ⊆ Ioo (backwards r) (backwards t) := by
    rintro _ ⟨i,m,rfl⟩
    exact ⟨sub_lt_sub_left (sub m).2 _,sub_lt_sub_left (sub m).1 _⟩
  have z (i) (mi : i ∈ backwards '' T) : ordinate J K.back (-p) i = k := by
    obtain ⟨j,mj,rfl⟩ := mi
    rw [back_ordinate,y _ mj]
  obtain ⟨s,u⟩ := w.back.left_group v
    (con.image backwards (continuous_const.sub continuous_id).continuousOn) sg z (fun e => both_turn (one e))
  refine ⟨s,?_⟩
  intro i mi j mj a g
  apply u (backwards i) (mem_image_of_mem _ mi) (backwards j) _ a.back g.back
  exact mj.symm.imp (fun q => ⟨sub_le_sub_left q.2 _,sub_le_sub_left q.1 _⟩)
    (fun q => ⟨sub_le_sub_left q.2 _,sub_le_sub_left q.1 _⟩)

theorem closed_wings : closure (wings L l r R) ⊆ Icc L l ∪ Icc r R :=
  closure_minimal (union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self)
    (isClosed_Icc.union isClosed_Icc)

theorem Twins.choose (w : Twins J K p m L l t r R)
    (sub : P ⊆ Ioo l r) (out : Q ⊆ wings L l r R)
    (sg : Signed m k) (one : k = 0 → t ∈ bothSet (signal J K p))
    (err : T ⊆ conflicts (Chord.image J K p) P Q)
    (con : IsPreconnected T) (y : ∀ i ∈ T, ordinate J K p i = k) :
    chosenSign J K p k T Q := by
  have s : closure Q ⊆ Icc L l ∪ Icc r R := (closure_mono out).trans closed_wings
  have miss : t ∉ T := by
    intro u
    obtain ⟨_,a,m,z,e⟩ := err u
    have ma := s (subset_closure m)
    have l0 : L ≤ l := w.ll.le
    have r0 : r ≤ R := w.rr.le
    have bound : a ∈ Icc L R :=
      ma.elim (fun h => ⟨h.1,h.2.trans (w.lt.trans w.st.tr).le⟩)
        (fun h => ⟨(w.st.lt.trans w.tr).le.trans h.1,h.2⟩)
    exact w.avoid_center (one ((y _ u).symm.trans (chosen_zero w.st.v))) ma
      ⟨w.st.live _ bound,w.st.v.front,e.symm,z⟩
  have sign : ∃ s, MissingSign J K p k s T (Icc L l ∪ Icc r R) := by
    by_cases q : ∀ i ∈ T, i < t
    · exact w.left_group (fun i m => ⟨(sub (err m).1).1,q _ m⟩) con sg y one
    push Not at q
    obtain ⟨u,n,le⟩ := q
    exact w.right_group (fun i m => ⟨lt_of_not_ge (fun l => miss (con.ordConnected.out m n ⟨l,le⟩)),
      (sub (err m).1).2⟩) con sg y one
  obtain ⟨z,h⟩ := sign
  exact sign_choice ⟨z,fun _ m _ w => h _ m _ (s w)⟩

end
end Tame.Level

end
