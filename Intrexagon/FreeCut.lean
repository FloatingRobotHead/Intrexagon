module

public import Intrexagon.ChoiceByLevel
public import Intrexagon.FlatHalves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

def unopposed (J : Camera) (K : Knot) (p a b c : ℝ) :=
  ∀ i ∈ Icc a b, ∀ j ∈ Icc b c, Bond J K p j i →
    ¬ Active (level J K p (ordinate J K p i)) i j

structure FreeCut (J : Camera) (K : Knot) (p a b c : ℝ) : Prop where
  ab : a < b
  bc : b < c
  live : ∀ u ∈ Icc a c, front J K p u
  value : ordinate J K p b ∉ extrema (ordinate J K p)
  free : unopposed J K p a b c

variable {J : Camera} {K : Knot} {p a b c i j k : ℝ} {g : ℝ → ℝ}

theorem extend_initial (s : Initial g i b) (bj : b ≤ j) : Initial g i j := by
  have gap := s.1
  obtain ⟨x,m,z⟩ := s.1
  refine ⟨⟨x,⟨m.1,m.2.trans_le bj⟩,z⟩,?_⟩
  intro u mu h
  rcases le_total u b with l|r
  · exact s.2 u ⟨mu.1,l⟩ h
  obtain ⟨y,⟨iy,yb⟩,pos⟩ := s.2 b ⟨m.1.trans m.2,le_rfl⟩ gap
  exact ⟨y,⟨iy,yb.trans_le r⟩,pos⟩

theorem FreeCut.left (s : FreeCut J K p a b c) : Icc a b ⊆ Icc a c :=
  Icc_subset_Icc_right s.bc.le

theorem FreeCut.right (s : FreeCut J K p a b c) : Icc b c ⊆ Icc a c :=
  Icc_subset_Icc_left s.ab.le

theorem FreeCut.miss (s : FreeCut J K p a b c)
    (mi : i ∈ Icc a b) (mj : j ∈ Icc b c) (d : Bond J K p j i) :
    ordinate J K p b ≠ ordinate J K p i := by
  intro eq
  have ne : i ≠ j := by rintro rfl; exact d.lt.false
  have ij := (mi.2.trans mj.1).lt_of_ne ne
  have reg : ordinate J K p i ∉ extrema (ordinate J K p) := eq ▸ s.value
  have f := nonextreme d.high rfl reg
  have full : Full (level J K p (ordinate J K p i)) j i :=
    ⟨Or.inr f.2.2,Or.inr ((minus_neg _ _).mpr f.2.1)⟩
  apply s.free i mi j mj d (active_of_full full ?_)
  by_contra z
  unfold NonflatGap at z
  push Not at z
  obtain ⟨u,iu,uj⟩ := exists_between ij
  have fix (x) (m : x ∈ Ioo i j) : ordinate J K p x = ordinate J K p i :=
    (s.live x ⟨mi.1.trans m.1.le,m.2.le.trans mj.2⟩).level_iff.mp (z x m)
  exact reg (Or.inl ⟨u,fix u ⟨iu,uj⟩,(show ∀ᶠ x in 𝓝 u, x ∈ Ioo i j from
    Ioo_mem_nhds iu uj).mono fun x w => (fix x w).le⟩)

theorem FreeCut.conflict (s : FreeCut J K p a b c)
    (m : i ∈ conflicts (Chord.image J K p) (Icc a b) (Icc b c)) :
    i < b ∧ ordinate J K p b ≠ ordinate J K p i := by
  obtain ⟨mi,j,mj,z,e⟩ := m
  have d : Bond J K p j i := ⟨s.live _ (s.right mj),s.live _ (s.left mi),e.symm,z⟩
  have n := s.miss mi mj d
  exact ⟨mi.2.lt_of_ne (by rintro rfl; exact n rfl),n⟩

theorem FreeCut.gap (s : FreeCut J K p a b c)
    (m : i ∈ conflicts (Chord.image J K p) (Icc a b) (Icc b c))
    (e : ordinate J K p i = k) : NonflatGap (level J K p k) i b := by
  obtain ⟨lt,ne⟩ := s.conflict m
  have fb := s.live b ⟨s.ab.le,s.bc.le⟩
  have z : level J K p k b ≠ 0 := fun n => ne ((fb.level_iff.mp n).trans e.symm)
  have u := (continuous_signal (layer J k) K p).continuousAt.eventually_ne z
  obtain ⟨x,mx,r⟩ := ((show ∀ᶠ x in 𝓝[<] b, x ∈ Ioo i b from Ioo_mem_nhdsLT lt).and
    (u.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨x,mx,r⟩

def initialChoice (g : ℝ → ℝ) (T : Set ℝ) (b : ℝ) :=
  (∀ i ∈ T, Initial g i b) ∨ (∀ i ∈ T, Initial (-g) i b)

theorem level_initial {T : Set ℝ} (c : IsPreconnected T)
    (z : ∀ i ∈ T, g i = 0) (gap : ∀ i ∈ T, NonflatGap g i b) : initialChoice g T b := by
  rcases T.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · exact Or.inl (by simp)
  have share (i) (mi : i ∈ T) : SameGap g (x,b) (i,b) := by
    intro u n
    constructor
    · intro e
      exact ⟨not_le.mp fun q => n (z u (c.ordConnected.out m mi ⟨e.1.le,q⟩)),e.2⟩
    intro e
    exact ⟨not_le.mp fun q => n (z u (c.ordConnected.out mi m ⟨e.1.le,q⟩)),e.2⟩
  exact (initial_choice (gap x m)).imp
    (fun a i mi => (share i mi).initial a) (fun a i mi => (share i mi).neg.initial a)

theorem FreeCut.choose (s : FreeCut J K p a b c) {T : Set ℝ}
    (sub : T ⊆ conflicts (Chord.image J K p) (Icc a b) (Icc b c))
    (con : IsPreconnected T) (on : ∀ i ∈ T, ordinate J K p i = k) :
    initialChoice (level J K p k) T b :=
  level_initial con (fun i m => (s.live i (s.left (sub m).1)).level_iff.mpr (on i m))
    (fun i m => s.gap (sub m) (on i m))

theorem FreeCut.signs (s : FreeCut J K p a b c) :
    byLevel J K p (Icc a b) (Icc b c) := by
  intro T sub con k on
  have no (i) (u : i ∈ T) (j) (v : j ∈ closure (Icc b c)) (d : Bond J K p j i) :
      ¬ Active (level J K p k) i j := by
    rw [← on i u]
    exact s.free i (sub u).1 j (isClosed_Icc.closure_subset v) d
  rcases s.choose sub con on with l|r
  · left
    intro i u j v d y
    exact no i u j v d (Or.inl ⟨extend_initial (l i u) (isClosed_Icc.closure_subset v).1,y⟩)
  right
  intro i u j v d y
  exact no i u j v d (Or.inr ⟨extend_initial (r i u) (isClosed_Icc.closure_subset v).1,y⟩)

theorem FreeCut.can (s : FreeCut J K p a b c) :
    clearable (Chord.image J K p) (Icc a b) (Icc b c) :=
  s.signs.motion (fun _ m => s.live _ (s.left m))
    (fun _ m => s.live _ (s.right (isClosed_Icc.closure_subset m)))

end
end Tame.Level

end
