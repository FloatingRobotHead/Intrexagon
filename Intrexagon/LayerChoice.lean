module

public import Intrexagon.LayerCatalog

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def LevelChoices (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  ∀ k, Signed m k → k ∈ extrema (ordinate J K p) → ∀ i ∈ Ioo (p-1) p,
    front J K p i → ordinate J K p i = k → ∃ w, Chosen (layer J k) K p w

variable {J : Camera} {K : Knot} {t r w k : ℝ} {C : Set ℝ} {m : Mode}

theorem Family.anchor (h : Family J K t C) (par : Parallel J K C) (r k : ℝ) :
    ∀ᶠ q : C in residual C, Similar J K q r → Chosen J K q t →
      ∀ i ∈ Ioo (q.val-1) q.val, front J K q i → ordinate J K q i = k →
      ∃ w, Chosen (layer J k) K q w := by
  let S := {i | front J K r i ∧ ordinate J K r i = k}
  obtain ⟨D,count,sub,dense⟩ := TopologicalSpace.exists_countable_dense_subset S
  filter_upwards [(eventually_countable_ball count).mpr fun w _ => h.layer_clean_both r k w]
    with q ok s v i m f y
  have mi : i ∈ S := ⟨(s.front _).mp f,by rwa [← s.ordinate]⟩
  obtain ⟨w,⟨u,d⟩,hw⟩ := mem_closure_iff.mp (dense mi) _ isOpen_Ioo m
  obtain ⟨fw,yw⟩ := sub hw
  refine ⟨w,v.translate (par _ q.property) d (sub_lt_iff_lt_add.mp u)
    ((s.front _).mpr fw) ?_ (ok w hw s)⟩
  rwa [s.ordinate]

theorem Family.all_layers (h : Family J K t C) (par : Parallel J K C) :
    ∀ᶠ q : C in residual C, Chosen J K q t → LevelChoices J K q .straight := by
  filter_upwards [eventually_countable_forall.mpr fun r : ℚ =>
    (eventually_countable_ball (extrema_countable (ordinate J K r))).mpr fun k _ =>
      h.anchor par r k] with q u v k _ e
  obtain ⟨r,s⟩ := h.rational par q.property
  rw [s.ordinate] at e
  exact u r k e s v

theorem Parallel.back (h : Parallel J K C) : Parallel J K.back (revSet C) := by
  rintro _ ⟨q,m,rfl⟩
  have e : Tendsto Neg.neg (𝓝 (-q)) (𝓝 q) := by simpa using continuous_neg.tendsto (-q)
  change ∀ᶠ i in 𝓝 (-q), J.L (ray K.back (-q) i) = 0
  filter_upwards [e.eventually (h q m)] with i hi
  simpa [ray,Knot.back] using hi

theorem Setting.all_layers (s : Setting J K t C m) :
    ∀ᶠ q : C in residual C, Chosen J K q t →
      LevelChoices J K q m ∧ LevelChoices J K.back (-q.val) m := by
  cases m with
  | plane =>
    refine Eventually.of_forall fun q v => ⟨?_,?_⟩
    · rintro k (rfl|e) _ _ _ _ _
      · exact ⟨t,by rwa [layer_zero]⟩
      contradiction
    rintro k (rfl|e) _ _ _ _ _
    · exact ⟨backwards t,by rw [layer_zero]; exact v.back⟩
    contradiction
  | straight =>
    let e := (Homeomorph.neg ℝ).image C
    have rev := (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
      (s.1.back.all_layers s.2.1.back)
    filter_upwards [s.1.all_layers s.2.1,rev] with q a b v
    exact ⟨a v,b v.back⟩

end
end Tame.Level

end
