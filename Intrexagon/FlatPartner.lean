module

public import Intrexagon.LastPositive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p L t R x a b : ℝ} {m : Mode}

theorem Chosen.flat_match (v : Chosen J K p t) (ma : a ∈ Ioo L t)
    (mate : Bond J K p a t) (flat : Flat (signal J K p) a) :
    ∃ u < t, ∀ᶠ l in 𝓝 t, signal J K p l = 0 → ∃ i ∈ Icc L u, Bond J K p i l := by
  obtain ⟨u,au,ut⟩ := exists_between ma.2
  obtain ⟨z,az,zt⟩ := exists_between mate.lt
  have on := v.mate mate.low mate.same
  have ne : (planeSites J K p t).2 ≠ alt J K p a := by
    rw [← on_alt v.mark]
    exact mate.lt.ne'
  have f := v.clean.free_here v.mark on ne (mem_insert _ _)
  have cov := f.cover on flat (Icc_mem_nhds ma.1 au) (Iio_mem_nhds az)
  obtain ⟨h,ct,cp⟩ := (on_front v.mark).near tendsto_const_nhds tendsto_id
  have hx : Tendsto (fun i => (proj J K p i).1) (𝓝 t) (𝓝 (planeSites J K p t).1) := by
    rw [on_proj v.mark] at cp
    exact cp.fst_nhds
  refine ⟨u,ut,?_⟩
  filter_upwards [h,ct.eventually (lt_mem_nhds zt),hx.eventually cov] with l fl zl hit eq
  obtain ⟨i,mi,y,yz,m⟩ := hit
  refine ⟨_,mi,on_front m,fl,?_,?_⟩
  · have c : (proj J K p l).2 = 0 := fl.level_iff.mp (by rw [level_zero]; exact eq)
    rw [on_proj m,← c]
  rw [on_alt m]
  exact lt_trans yz zl

theorem Chosen.early_mixed (v : Chosen J K p t) (ma : a ∈ Ioo L t)
    (mate : Bond J K p a t) (flat : Flat (signal J K p) a)
    (mix : MixedLeft (signal J K p) t) (m : Mode) : EarlyForward J K p m L t := by
  obtain ⟨u,ut,e⟩ := v.flat_match ma mate flat
  refine ⟨u,ut,?_⟩
  apply ((mix.late (continuous_signal J K p) ut).and_eventually
    (e.filter_mono nhdsWithin_le_nhds)).mono
  rintro l ⟨⟨x,ux,last⟩,h⟩
  obtain ⟨i,mi,b⟩ := h last.zero
  exact ⟨i,mi,last.forward (mi.2.trans_lt ux) b⟩

theorem NoHigher.cut_mixed (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[<] t))
    (ma : a ∈ Ioo L t) (mate : Bond J K p a t) (flat : Flat (signal J K p) a)
    (mix : MixedLeft (signal J K p) t) (m : Mode) : LowerCuts J K p m L t :=
  (v.early_mixed ma mate flat mix m).ready r v reg h

end
end Tame.Level

end
