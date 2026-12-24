module

public import Intrexagon.Fixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Horizontal
open Set Filter Topology
noncomputable section

variable {V A B C D : Set Pt} {a b c d x y : ℝ}

private theorem pivot_right (v : Pivot V) (mb : Movable B (0,b)) (aa : (0,a) ∈ A)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D) (m : Movable A (0,a) ∨ Movable C (0,c))
    (ac : a < c) (da : d < a) (db : d < b) : Solved V A B C D := by
  apply Solved.unreverse
  exact pivot_left (a := -b) (b := -a) (c := -d) (d := -c) v.reverse
    (by simpa using mb.reverse) (by simpa using neg_mem aa) (by simpa using neg_mem dd)
    (by simpa using neg_mem cc)
    (by simpa using m.imp Movable.reverse Movable.reverse)
    (neg_lt_neg ac) (neg_lt_neg da) (neg_lt_neg db)

private theorem fixed_right (v : Pivot V) (bb : (0,b) ∈ B)
    (ma : Movable A (0,a)) (mc : Movable C (0,c)) (md : Movable D (0,d))
    (cb : c < b) (ac : a < c) : Solved V A B C D := by
  apply Solved.unreverse
  exact fixed_left (a := -b) (b := -a) (c := -d) (d := -c) v.reverse
    (by simpa using neg_mem bb) (by simpa using ma.reverse) (by simpa using md.reverse)
    (by simpa using mc.reverse) (neg_lt_neg cb) (neg_lt_neg ac)

theorem same (v : Pivot V) (aa : (0,a) ∈ A) (bb : (0,b) ∈ B)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D)
    (m : rich (Movable A (0,a)) (Movable B (0,b)) (Movable C (0,c)) (Movable D (0,d)))
    (ac : a < c) (db : d < b) (ad : a ≠ d) (bc : b ≠ c) : Solved V A B C D := by
  have bd : Movable B (0,b) ∨ Movable D (0,d) := by unfold rich at m; tauto
  have ca : Movable A (0,a) ∨ Movable C (0,c) := by unfold rich at m; tauto
  rcases bc.lt_or_gt with bc|cb
  · by_cases ma : Movable A (0,a)
    · exact pivot_left v ma bb cc dd bd db bc ac
    obtain ⟨mb,mc,md⟩ : Movable B (0,b) ∧ Movable C (0,c) ∧ Movable D (0,d) := by
      unfold rich at m; tauto
    rcases ad.lt_or_gt with ad|da
    · exact fixed_left v aa mb mc md ad db
    · exact pivot_right v mb aa cc dd ca ac da db
  · rcases ad.lt_or_gt with ad|da
    · exact outer v aa bb cc dd m ac ad cb db
    by_cases mb : Movable B (0,b)
    · exact pivot_right v mb aa cc dd ca ac da db
    obtain ⟨ma,mc,md⟩ : Movable A (0,a) ∧ Movable C (0,c) ∧ Movable D (0,d) := by
      unfold rich at m; tauto
    exact fixed_right v bb ma mc md cb ac

private theorem split {u w : Pt} (wu : w.1 = u.1) (ua : u ∈ A) (wc : w ∈ C)
    (m : Movable A u ∨ Movable C w) :
    ∃ᶠ p in 𝓝 (u,w), p.1 ∈ A ∧ p.2 ∈ C ∧ p.1.1 < p.2.1 := by
  rw [frequently_iff]
  intro W h
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp h
  rcases m with ma|mc
  · obtain ⟨z,hz,za,zu⟩ := frequently_iff.mp ma.1 hu
    exact ⟨(z,w),sub ⟨hz,mem_of_mem_nhds hv⟩,za,wc,zu.trans_eq wu.symm⟩
  · obtain ⟨z,hz,zc,wz⟩ := frequently_iff.mp mc.2 hv
    exact ⟨(u,z),sub ⟨mem_of_mem_nhds hu,hz⟩,ua,zc,wu.symm.trans_lt wz⟩

theorem different (v : (0,0) ∈ V) (aa : (x,a) ∈ A) (bb : (y,b) ∈ B)
    (cc : (x,c) ∈ C) (dd : (y,d) ∈ D)
    (m₁ : Movable A (x,a) ∨ Movable C (x,c)) (m₂ : Movable D (y,d) ∨ Movable B (y,b))
    (yx : y < x) (ac : a < c) (db : d < b) : Solved V A B C D := by
  let p : Pt × Pt := ((x,a),(x,c))
  let q : Pt × Pt := ((y,d),(y,b))
  have lo : area p.2 q.1 p.1 < 0 := by
    unfold area p q
    dsimp only
    linarith only [mul_pos (sub_pos.mpr yx) (sub_pos.mpr ac)]
  have hi : 0 < area p.2 q.1 q.2 := by
    simpa [area,p,q] using mul_pos (sub_pos.mpr yx) (sub_pos.mpr db)
  have hp : ∀ᶠ z in 𝓝 p, y < z.1.1 ∧ area z.2 q.1 z.1 < 0 ∧ 0 < area z.2 q.1 q.2 :=
    (tendsto_id.fst_nhds.fst_nhds.eventually (lt_mem_nhds yx)).and
      (((area_lim tendsto_id.snd_nhds tendsto_const_nhds tendsto_id.fst_nhds).eventually
        (gt_mem_nhds lo)).and
      ((area_lim tendsto_id.snd_nhds tendsto_const_nhds tendsto_const_nhds).eventually
        (lt_mem_nhds hi)))
  obtain ⟨u,⟨ua,uc,ul⟩,yu,low,high⟩ := ((split (u := (x,a)) (w := (x,c)) rfl aa cc m₁).and_eventually hp).exists
  have hq : ∀ᶠ z in 𝓝 q, z.2.1 < u.1.1 ∧ area u.2 z.1 u.1 < 0 ∧ 0 < area u.2 z.1 z.2 :=
    (tendsto_id.snd_nhds.fst_nhds.eventually (gt_mem_nhds yu)).and
      (((area_lim tendsto_const_nhds tendsto_id.fst_nhds tendsto_const_nhds).eventually
        (gt_mem_nhds low)).and
      ((area_lim tendsto_const_nhds tendsto_id.fst_nhds tendsto_id.snd_nhds).eventually
        (lt_mem_nhds high)))
  obtain ⟨w,⟨wd,wb,wl⟩,wu,l,h⟩ := ((split (u := (y,d)) (w := (y,b)) rfl dd bb m₂).and_eventually hq).exists
  exact ⟨_,v,_,ua,_,wb,_,uc,_,wd,(at_origin ..).mpr ⟨wl,wu,ul⟩,l,h⟩

end
end Tame.Horizontal

end
