module

public import Intrexagon.PlaneFree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def NoLower (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, ¬ Bond J K p i t

def FlatLower (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, Bond J K p i t → Flat (signal J K p) i

def OneSide (g : ℝ → ℝ) (L t : ℝ) :=
  (∀ i ∈ Ico L t, ¬ Minus g i) ∨ (∀ i ∈ Ico L t, ¬ Plus g i)

def LeftType (J : Camera) (K : Knot) (p L t : ℝ) :=
  NoLower J K p L t ∨
  (FlatLower J K p L t ∧ OneSide (signal J K p) L t) ∨
  LiveLower J K p t ∨
  (MixedLeft (signal J K p) t ∧ ∃ i ∈ Ioo L t, Bond J K p i t ∧ Flat (signal J K p) i)

def RightType (J : Camera) (K : Knot) (p t R : ℝ) :=
  UpperFrom J K p t (𝓝[>] t) ∨ NoHigher J K.back (-p) (backwards R) (backwards t)

variable {J : Camera} {K : Knot} {p L t R i j l r : ℝ} {m : Mode}

theorem Target.extreme_interval (s : Target J K p L t R) (v : Chosen J K p t)
    {S : Set ℝ} (sub : S ⊆ Icc L R) (atT : t ∈ S) (c : IsPreconnected S)
    (h : ∀ i ∈ S, i ≠ t → ordinate J K p i ∈ extrema (ordinate J K p)) :
    FlatRange J K p S := by
  have ct : ContinuousOn (ordinate J K p) S := s.cont_proj.snd.mono sub
  have inc : ordinate J K p '' S ⊆ insert (ordinate J K p t) (extrema (ordinate J K p)) := by
    rintro _ ⟨i,m,rfl⟩
    rcases eq_or_ne i t with rfl|ne
    · exact mem_insert _ _
    exact Or.inr (h i m ne)
  have one := ((extrema_countable _).insert _).isTotallyDisconnected _ inc (c.image _ ct)
  intro i m
  rw [← level_zero]
  apply (s.live i (sub m)).level_iff.mpr
  exact (one (mem_image_of_mem _ m) (mem_image_of_mem _ atT)).trans (congrArg Prod.snd (on_proj v.mark))

theorem left_shrink {P : ℝ → Prop} (lt : L < t) (e : ∀ᶠ i in 𝓝[<] t, P i) :
    ∃ l ∈ Ico L t, ∀ i ∈ Ico l t, P i := by
  obtain ⟨l,h,w⟩ := (nhdsLT_basis_Ico t).eventually_iff.mp
    (e.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT lt)))
  exact ⟨l,⟨(w (show l ∈ Ico l t from ⟨le_rfl,h⟩)).2.1.le,h⟩,fun _ m => (w m).1⟩

theorem right_shrink {P : ℝ → Prop} (tr : t < R) (e : ∀ᶠ i in 𝓝[>] t, P i) :
    ∃ r ∈ Ioc t R, ∀ i ∈ Ioc t r, P i := by
  obtain ⟨r,h,w⟩ := (nhdsGT_basis_Ioc t).eventually_iff.mp
    (e.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT tr)))
  exact ⟨r,⟨h,(w (show r ∈ Ioc t r from ⟨h,le_rfl⟩)).2.2.le⟩,fun _ m => (w m).1⟩

theorem left_missing {P : ℝ → Prop} (no : ¬ ∃ᶠ i in 𝓝[<] t, P i) :
    ∀ᶠ i in 𝓝[<] t, ¬ ∃ᶠ j in 𝓝 i, P j := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr (not_frequently.mp no),
    self_mem_nhdsWithin] with i hi mi
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds mi)] at hi
  exact not_frequently.mpr hi

theorem select_left (J : Camera) (K : Knot) (p : ℝ) (lt : L < t) :
    ∃ l ∈ Ico L t, LeftType J K p l t := by
  by_cases live : LiveLower J K p t
  · exact ⟨L,⟨le_rfl,lt⟩,Or.inr (Or.inr (Or.inl live))⟩
  have fl : ∀ᶠ i in 𝓝[<] t, Bond J K p i t → Flat (signal J K p) i :=
    (not_frequently.mp live).mono fun _ w h => by_contra fun e => w ⟨h,e⟩
  by_cases hit : ∃ᶠ i in 𝓝[<] t, Bond J K p i t
  · by_cases mix : MixedLeft (signal J K p) t
    · obtain ⟨i,b,u,w⟩ := (hit.and_eventually
        ((show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo L t from Ioo_mem_nhdsLT lt).and fl)).exists
      exact ⟨L,⟨le_rfl,lt⟩,Or.inr (Or.inr (Or.inr ⟨mix,i,u,b,w b⟩))⟩
    rcases not_and_or.mp mix with z|z
    · obtain ⟨l,ml,s⟩ := left_shrink lt (fl.and (left_missing z))
      exact ⟨l,ml,Or.inr (Or.inl ⟨fun _ m => (s _ m).1,Or.inr (fun _ m => (s _ m).2)⟩)⟩
    obtain ⟨l,ml,s⟩ := left_shrink lt (fl.and (left_missing z))
    exact ⟨l,ml,Or.inr (Or.inl ⟨fun _ m => (s _ m).1,Or.inl (fun _ m => (s _ m).2)⟩)⟩
  obtain ⟨l,m,w⟩ := left_shrink lt (not_frequently.mp hit)
  exact ⟨l,m,Or.inl w⟩

theorem Chosen.select_right (v : Chosen J K p t) (tr : t < R) :
    ∃ r ∈ Ioc t R, RightType J K p t r := by
  by_cases h : UpperFrom J K p t (𝓝[>] t)
  · exact ⟨R,⟨tr,le_rfl⟩,Or.inl h⟩
  obtain ⟨r,mr,s⟩ := right_shrink tr (not_frequently.mp h)
  refine ⟨r,mr,Or.inr ?_⟩
  intro i mi b
  have q := reverse_ico mi
  have d := b.back
  rw [back_twice,neg_neg,back_back] at d
  apply s _ q
  exact ⟨_,by rw [← on_alt v.mark]; exact d.lt,v.mate d.high d.same.symm⟩

theorem NoLower.free (h : NoLower J K p L t) (m : Mode) : EndFree J K p m L t :=
  fun _ mi e => h _ mi e.bond

end
end Tame.Level

end
