module

public import Intrexagon.ArcRays
public import Intrexagon.MotionCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

theorem locally_constant_on {α : Type} [TopologicalSpace α] {s : Set α}
    (c : IsPreconnected s) {P : α → Prop}
    (h : ∀ a ∈ s, ∀ᶠ b in 𝓝 a, b ∈ s → (P b ↔ P a))
    {x : α} (xs : x ∈ s) (p : P x) : ∀ y ∈ s, P y := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp c
  have lc : IsLocallyConstant (fun a : s => P a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    filter_upwards [(continuous_subtype_val.tendsto a).eventually (h a a.property)]
      with b hb using propext (hb b.property)
  exact fun y ys => (lc.apply_eq_of_preconnectedSpace ⟨x,xs⟩ ⟨y,ys⟩).mp p

def SameGap (g : ℝ → ℝ) (x y : Times) :=
  ∀ u, g u ≠ 0 → (u ∈ Ioo x.1 x.2 ↔ u ∈ Ioo y.1 y.2)

variable {g : ℝ → ℝ} {x y : Times} {S : Set Times}

theorem SameGap.neg (h : SameGap g x y) : SameGap (-g) x y :=
  fun u hu => h u (by simpa using hu)

theorem SameGap.initial (h : SameGap g x y) (f : Initial g x.1 x.2) :
    Initial g y.1 y.2 := by
  obtain ⟨u,hu,nu⟩ := f.1
  refine ⟨⟨u,(h u nu).mp hu,nu⟩,?_⟩
  rintro r ⟨_,ry⟩ ⟨v,⟨yv,vr⟩,nv⟩
  obtain ⟨xv,vx⟩ := (h v nv).mpr ⟨yv,vr.trans_le ry⟩
  have vm := lt_min vr vx
  obtain ⟨w,⟨xw,wm⟩,pw⟩ := f.2 (min r x.2) ⟨xv.trans vm,min_le_right _ _⟩
    ⟨v,⟨xv,vm⟩,nv⟩
  have wy := (h w pw.ne').mp ⟨xw,wm.trans_le (min_le_right _ _)⟩
  exact ⟨w,⟨wy.1,wm.trans_le (min_le_left _ _)⟩,pw⟩

theorem same_gap (c : IsPreconnected S) (z : ∀ a ∈ S, g a.1 = 0 ∧ g a.2 = 0)
    (xs : x ∈ S) (ys : y ∈ S) : SameGap g x y := by
  have both (a b : Times) (ha : a ∈ S) (hb : b ∈ S)
      (u : ℝ) (n : g u ≠ 0) (m : u ∈ Ioo a.1 a.2) : u ∈ Ioo b.1 b.2 := by
    constructor
    · by_contra! bu
      obtain ⟨w,ws,rfl⟩ := (c.image Prod.fst continuous_fst.continuousOn).ordConnected.out
        (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) (show u ∈ Icc a.1 b.1 from ⟨m.1.le,bu⟩)
      exact n (z w ws).1
    by_contra! ub
    obtain ⟨w,ws,rfl⟩ := (c.image Prod.snd continuous_snd.continuousOn).ordConnected.out
      (mem_image_of_mem _ hb) (mem_image_of_mem _ ha) (show u ∈ Icc b.2 a.2 from ⟨ub,m.2.le⟩)
    exact n (z w ws).2
  exact fun u n => ⟨both x y xs ys u n,both y x ys xs u n⟩

variable {J : Camera} {K : Knot} {p L t R k : ℝ} {m : Mode}

theorem Target.faithful_track (h : Target J K p L t R) (v : Faithful J) :
    Flow.Track (Chord.image J K p) L t R := by
  obtain ⟨H,_,a⟩ := chart v (h.lt.le.trans h.tr.le) h.live
  refine ⟨h.lt,h.tr,(H.continuous.comp K.continuous).continuousOn.congr
    (fun i hi => (a i hi).symm),?_⟩
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|e|l
  · exact (h.diff_alt v hi.1 l hj.2 (congrArg Prod.snd eq) (congrArg Prod.fst eq)).elim
  · exact e
  exact (h.diff_alt v hj.1 l hi.2 (congrArg Prod.snd eq.symm) (congrArg Prod.fst eq.symm)).elim

theorem Target.track (h : Target J K p L t R) (v : Chosen J K p t) :
    Flow.Track (Chord.image J K p) L t R :=
  h.faithful_track v.faithful

abbrev errors (J : Camera) (K : Knot) (p L t R : ℝ) :=
  faults (Chord.image J K p) L t R

theorem Target.bond (h : Target J K p L t R)
    (a : x ∈ errors J K p L t R) : Bond J K p x.2 x.1 :=
  ⟨h.live _ (Icc_subset_Icc_left h.lt.le (Ioc_subset_Icc_self a.1.2)),
   h.live _ (Icc_subset_Icc_right h.tr.le (Ico_subset_Icc_self a.1.1)),a.2.1.symm,a.2.2⟩

theorem OrderedSides.inactive (h : OrderedSides J K p m L t R)
    (a : x ∈ errors J K p L t R) (e : ordinate J K p x.1 = k) (s : Signed m k) :
    ¬ Active (level J K p k) x.1 x.2 :=
  fun r => h.noB _ a.1.1 _ a.1.2 ((h.bond a).act e s r)

theorem OrderedSides.pinned (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (xs : x ∈ S) (e : ordinate J K p x.1 = k) (s : Signed m k) (nz : k ≠ 0) :
    ∀ y ∈ S, ordinate J K p y.1 = k := by
  have zero : ordinate J K p t = 0 := by rw [ordinate,on_proj v.mark]
  refine locally_constant_on c (P := fun y => ordinate J K p y.1 = k) ?_ xs e
  intro y ys
  have live : front J K p y.1 := by
    rcases inc ys with rfl|z
    · exact on_front v.mark
    exact (h.bond z).high
  by_cases onk : ordinate J K p y.1 = k
  · have ne : y ≠ (t,t) := by rintro rfl; exact nz (onk.symm.trans zero)
    have a := (inc ys).resolve_left ne
    have b := h.bond a
    have nf : ¬ Full (level J K p k) y.2 y.1 :=
      fun f => h.inactive a onk s (active_of_full f (v.cross_gap fail a.1.1.2 a.1.2.1 k))
    filter_upwards [pin_level b.high b.low nf, eventually_ne_nhds ne] with w u g ws
    exact iff_of_true (u (h.bond ((inc ws).resolve_left g))) onk
  have lim : Tendsto (fun w : Times => ordinate J K p w.1) (𝓝 y) (𝓝 (ordinate J K p y.1)) :=
    (live.near tendsto_const_nhds (continuous_fst.tendsto y)).2.2.snd_nhds
  filter_upwards [lim.eventually (eventually_ne_nhds onk)] with w z _
  exact iff_of_false z onk

theorem OrderedSides.same_gap (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (c : IsPreconnected S)
    (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (lev : ∀ w ∈ S, ordinate J K p w.1 = k) (xs : x ∈ S) (ys : y ∈ S) :
    SameGap (level J K p k) x y := by
  refine Tame.Level.same_gap c ?_ xs ys
  intro w ws
  have e := lev w ws
  rcases inc ws with rfl|a
  · exact ⟨(on_front v.mark).level_iff.mpr e,(on_front v.mark).level_iff.mpr e⟩
  have b := h.bond a
  exact ⟨b.high.level_iff.mpr e,b.low.level_iff.mpr (b.on.trans e)⟩

theorem OrderedSides.no_diagonal (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (lev : ∀ w ∈ S, ordinate J K p w.1 = k) (xs : x ∈ S)
    (a : x ∈ errors J K p L t R) : S ⊆ errors J K p L t R := by
  intro y ys
  rcases inc ys with rfl|z
  · obtain ⟨u,m,n⟩ := v.cross_gap fail a.1.1.2 a.1.2.1 k
    have bad := (h.same_gap v c inc lev xs ys u n).mp m
    exact (lt_irrefl t (bad.1.trans bad.2)).elim
  exact z

end
end Tame.Level

end
