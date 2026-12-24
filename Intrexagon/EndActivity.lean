module

public import Intrexagon.BackBoxes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p i j t : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem gap_at (nf : ¬ Flat g t) (it : i < t) (tj : t < j) : NonflatGap g i j := by
  by_contra none
  apply nf
  filter_upwards [Ioo_mem_nhds it tj] with u hu
  exact by_contra fun nz => none ⟨u,hu,nz⟩

theorem initial_at (nf : ¬ Flat g t)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j), w.1 < t ∧ t < w.2 ∧ Initial g w.1 w.2) :
    Plus g t := by
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨l,r,⟨lt,tr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨⟨a,b⟩,⟨at',tb,init⟩,la⟩ := (h.and_eventually
    ((continuous_fst.tendsto (t,j)).eventually (lt_mem_nhds lt))).exists
  have d := lt_min tr tb
  obtain ⟨u,⟨au,um⟩,pos⟩ := init.2 (min r b) ⟨at'.trans d,min_le_right _ _⟩ (gap_at nf at' d)
  exact ⟨u,sub ⟨la.trans au,um.trans_le (min_le_left _ _)⟩,pos⟩

theorem active_at (nf : ¬ Flat g t)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j), w.1 < t ∧ t < w.2 ∧ Active g w.1 w.2) :
    Full g j t := by
  simp only [Active,and_or_left,frequently_or_distrib] at h
  rcases h with a|a
  · have pos := initial_at nf (a.mono fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩)
    exact ⟨far_closed (a.mono fun _ z => z.2.2.2),Or.inr ((minus_neg _ _).mpr pos)⟩
  have neg := initial_at (g := -g) (fun e => nf (by simpa using e.neg))
    (a.mono fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩)
  exact ⟨Or.inr ((plus_neg _ _).mp neg),far_closed (a.mono fun _ z => z.2.2.2)⟩

theorem Chosen.end_B (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (hj : Chord.front J K p j) (tj : t < j) (jt : j < t+1)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j), w.1 < t ∧ t < w.2 ∧ StraddleB J K p m w.1 w.2) :
    FullLower J K p t (planeSites J K p t).1 (planeSites J K p t).2 j := by
  have b := bond_limit v.faithful (on_front v.mark) hj tj jt (h.mono fun _ z => z.2.2.bond)
  have e : (proj J K p j).2 = 0 := by rw [b.same,on_proj v.mark]
  have y := hj.mark e
  rw [layer_zero,b.same,on_proj v.mark] at y
  refine ⟨⟨alt J K p j,by rw [← on_alt v.mark]; exact b.lt,y⟩,?_⟩
  by_contra bad
  have miss : ¬ Full (level J K p 0) j t := by rwa [level_zero]
  apply bad
  apply active_at (v.not_flat fail)
  apply (h.and_eventually (pin_level b.high b.low miss)).mono
  rintro w ⟨⟨a,c,u⟩,l⟩
  exact ⟨a,c,by rw [← level_zero]; exact u.act (l u.bond) (Or.inl rfl)⟩

def Hard (J : Camera) (K : Knot) (p t i : ℝ) :=
  FullLower J K p t (planeSites J K p t).1 (planeSites J K p t).2 i

theorem Hard.back (a : Hard J K p t i) (v : Chosen J K p t) :
    Hard J K.back (-p) (backwards t) (backwards i) := by
  unfold Hard
  rw [site_eq (back_on v.mark)]
  exact FullLower.back a

end
end Tame.Level

end
