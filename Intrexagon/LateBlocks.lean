module

public import Intrexagon.ExtraReplacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j : ℝ} {m : Mode} {f : ℝ → ℝ}

theorem varies {u v : ℝ} (r : ∃ i ∈ Ioo u v, f i ∉ extrema f)
    (k : ℝ) : ∃ i ∈ Ioo u v, f i ≠ k := by
  by_contra! h
  obtain ⟨i,m,e⟩ := r
  exact e (Or.inl ⟨i,rfl,(show ∀ᶠ j in 𝓝 i, j ∈ Ioo u v from
    Ioo_mem_nhds m.1 m.2).mono fun j n => ((h j n).trans (h i m).symm).le⟩)

theorem variable_interval (r : ∃ᶠ i in 𝓝[<] t, f i ∉ extrema f)
    (at' : a < t) (k : ℝ) : ∃ i ∈ Ioo a t, f i ≠ k :=
  varies ((nhdsLT_basis t).frequently_iff.mp r a at') k

theorem RegularLevels.shorten (r : RegularLevels J K p (𝓝[<] t)) (at' : a < t) (m : Mode) :
    ∃ b ∈ Ioo a t, ∀ i ∈ Ioo b t, ∀ j, Earlier J K p m i j → a < j := by
  obtain ⟨x,⟨ax,xt⟩,nx⟩ := variable_interval r at' (ordinate J K p a)
  refine ⟨x,⟨ax,xt⟩,?_⟩
  intro i mi j h
  by_contra! ja
  have w := (BlockLE.const h (ja.trans_lt (ax.trans mi.1))).2
  exact nx ((w x ⟨ja.trans ax.le,mi.1.le⟩).trans (w a ⟨ja,(ax.trans mi.1).le⟩).symm)

theorem RegularLevels.gap_left (r : RegularLevels J K p (𝓝[<] t)) (at' : a < t) :
    NonflatGap (signal J K p) a t := by
  obtain ⟨i,m,nz⟩ := variable_interval r at' 0
  refine ⟨i,m,?_⟩
  intro z
  exact nz (show alt J K p i * signal J K p i = 0 by rw [z,mul_zero])

theorem back_ordinate (J : Camera) (K : Knot) (p t : ℝ) :
    ordinate J K.back (-p) (backwards t) = ordinate J K p t := by
  simp only [ordinate,proj,alt,back_ray]

theorem back_extreme (i0 : ordinate J K p i ∉ extrema (ordinate J K p)) :
    ordinate J K.back (-p) (backwards i) ∉ extrema (ordinate J K.back (-p)) := by
  rw [back_ordinate]
  rintro (⟨j,h,w⟩|⟨j,h,w⟩)
  · have x := (back_tendsto j).eventually w
    simp only [back_ordinate] at x
    exact i0 (Or.inl ⟨backwards j,by rw [← h,← back_ordinate J K p (backwards j),back_back],x⟩)
  have x := (back_tendsto j).eventually w
  simp only [back_ordinate] at x
  exact i0 (Or.inr ⟨backwards j,by rw [← h,← back_ordinate J K p (backwards j),back_back],x⟩)

theorem RegularLevels.back_right (r : RegularLevels J K p (𝓝[>] t)) :
    RegularLevels J K.back (-p) (𝓝[<] (backwards t)) :=
  (back_nhds t).1.frequently ((show ∃ᶠ i in 𝓝[>] t,
    ordinate J K p i ∉ extrema (ordinate J K p) from r).mono fun _ u => back_extreme u)

end
end Tame.Level

end
