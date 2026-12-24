module

public import Intrexagon.ExtremeLevels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p i j k : ℝ} {U : Pt}

theorem miss_up (hi : front J K p i) (hj : front J K p j) :
    ¬ Far (level J K p k) i j ↔
      (∀ᶠ a in 𝓝 i, ordinate J K p a ≤ k) ∧ (∀ᶠ c in 𝓝 j, k ≤ ordinate J K p c) := by
  simp only [Far,not_or,near_plus hi,near_minus hj,not_frequently,not_lt]

theorem miss_down (hi : front J K p i) (hj : front J K p j) :
    ¬ Far (-level J K p k) i j ↔
      (∀ᶠ a in 𝓝 i, k ≤ ordinate J K p a) ∧ (∀ᶠ c in 𝓝 j, ordinate J K p c ≤ k) := by
  simp only [Far,not_or,plus_neg,minus_neg,near_minus hi,near_plus hj,not_frequently,not_lt]

theorem fixed_up (hi : front J K p i) (hj : front J K p j)
    (fx : Fixed J K p i j U) (sign : 0 < U.2) : Far (level J K p k) i j := by
  by_contra miss
  obtain ⟨a,c,ε,G,ca,cc,_,cg,e⟩ := fx
  obtain ⟨l,r⟩ := (miss_up hi hj).mp miss
  obtain ⟨n,⟨pos,eq⟩,ll,rr,up⟩ := (e.and ((ca.eventually l).and
    ((cc.eventually r).and (cg.snd_nhds.eventually (lt_mem_nhds sign))))).exists
  have y : ordinate J K p (a n) = ordinate J K p (c n) + ε n * (G n).2 :=
    congrArg Prod.snd eq
  exact (lt_add_of_pos_right _ (mul_pos pos up)).not_ge (y ▸ ll.trans rr)

theorem fixed_down (hi : front J K p i) (hj : front J K p j)
    (fx : Fixed J K p i j U) (sign : U.2 < 0) : Far (-level J K p k) i j := by
  by_contra miss
  obtain ⟨a,c,ε,G,ca,cc,_,cg,e⟩ := fx
  obtain ⟨l,r⟩ := (miss_down hi hj).mp miss
  obtain ⟨n,⟨pos,eq⟩,ll,rr,down⟩ := (e.and ((ca.eventually l).and
    ((cc.eventually r).and (cg.snd_nhds.eventually (gt_mem_nhds sign))))).exists
  have y : ordinate J K p (a n) = ordinate J K p (c n) + ε n * (G n).2 :=
    congrArg Prod.snd eq
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg pos down)).not_ge (y ▸ rr.trans ll)

theorem pin_up (hi : front J K p i) (hj : front J K p j)
    (miss : ¬ Far (level J K p k) i j) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), proj J K p w.1 = proj J K p w.2 →
      ordinate J K p w.2 = k ∧ ¬ Far (level J K p k) w.1 w.2 := by
  obtain ⟨l,r⟩ := (miss_up hi hj).mp miss
  have si : ∀ᶠ a in 𝓝 i, front J K p a := (hi.near tendsto_const_nhds tendsto_id).1
  have sj : ∀ᶠ c in 𝓝 j, front J K p c := (hj.near tendsto_const_nhds tendsto_id).1
  filter_upwards [(si.and l.eventually_nhds).prod_nhds (sj.and r.eventually_nhds)]
    with w h e
  obtain ⟨⟨f,g⟩,u,v⟩ := h
  exact ⟨(le_trans (le_of_eq (congrArg Prod.snd e.symm)) g.self_of_nhds).antisymm v.self_of_nhds,
    (miss_up f u).mpr ⟨g,v⟩⟩

theorem pin_down (hi : front J K p i) (hj : front J K p j)
    (miss : ¬ Far (-level J K p k) i j) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), proj J K p w.1 = proj J K p w.2 →
      ordinate J K p w.2 = k ∧ ¬ Far (-level J K p k) w.1 w.2 := by
  obtain ⟨l,r⟩ := (miss_down hi hj).mp miss
  have si : ∀ᶠ a in 𝓝 i, front J K p a := (hi.near tendsto_const_nhds tendsto_id).1
  have sj : ∀ᶠ c in 𝓝 j, front J K p c := (hj.near tendsto_const_nhds tendsto_id).1
  filter_upwards [(si.and l.eventually_nhds).prod_nhds (sj.and r.eventually_nhds)]
    with w h e
  obtain ⟨⟨f,g⟩,u,v⟩ := h
  exact ⟨v.self_of_nhds.antisymm (g.self_of_nhds.trans_eq (congrArg Prod.snd e)),
    (miss_down f u).mpr ⟨g,v⟩⟩

end
end Tame.Level

end
