module

public import Intrexagon.MissingSide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {g : ℝ → ℝ} {i j : ℝ}

theorem far_closed (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Far g w.2 w.1) : Far g j i := by
  by_contra fail
  obtain ⟨np,nm⟩ := not_or.mp fail
  have miss1 : ∀ᶠ x in 𝓝 i, ¬ Minus g x :=
    (not_frequently.mp nm).eventually_nhds.mono fun _ e => not_frequently.mpr e
  have miss2 : ∀ᶠ y in 𝓝 j, ¬ Plus g y :=
    (not_frequently.mp np).eventually_nhds.mono fun _ e => not_frequently.mpr e
  obtain ⟨_,a,b,c⟩ := (h.and_eventually (miss1.prod_nhds miss2)).exists
  exact a.elim c b

theorem initial_limit (gap : NonflatGap g i j) (no : ¬ Plus g i)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Initial g w.1 w.2) : Initial g i j := by
  refine ⟨gap,?_⟩
  rintro r ⟨_,rj⟩ ⟨u,⟨iu,ur⟩,nz⟩
  obtain ⟨l,b,⟨li,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (not_frequently.mp no)
  obtain ⟨m,um,mr⟩ := exists_between ur
  obtain ⟨⟨x,y⟩,init,⟨lx,xu⟩,my⟩ := (h.and_eventually
    ((eventually_mem_set.mpr (Ioo_mem_nhds li iu)).prod_nhds
    (eventually_mem_set.mpr (Ioi_mem_nhds (mr.trans_le rj))))).exists
  obtain ⟨v,⟨xv,vm⟩,pos⟩ := init.2 m ⟨xu.trans um,le_of_lt my⟩ ⟨u,⟨xu,um⟩,nz⟩
  have iv : i < v := by
    by_contra! vi
    exact sub ⟨lx.trans xv,vi.trans_lt ib⟩ pos
  exact ⟨v,⟨iv,vm.trans mr⟩,pos⟩

theorem active_limit_up (gap : NonflatGap g i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Initial g w.1 w.2 ∧ Far g w.2 w.1) :
    Active g i j := by
  have f := far_closed (h.mono fun _ r => r.2)
  by_cases plus : Plus g i
  · exact active_of_full ⟨f,Or.inr ((minus_neg _ _).mpr plus)⟩ gap
  exact Or.inl ⟨initial_limit gap plus (h.mono fun _ r => r.1),f⟩

theorem active_limit (gap : NonflatGap g i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Active g w.1 w.2) : Active g i j := by
  simp only [Active,frequently_or_distrib] at h
  rcases h with pos|neg
  · exact active_limit_up gap pos
  have p := active_limit_up (g := -g) (by simpa [NonflatGap] using gap) neg
  simpa only [Active,neg_neg,or_comm] using p

end
end Tame.Level

end
