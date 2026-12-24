module

public import SweepWindow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep

theorem order_impossible {σ T₀ T R B d : ℝ}
    {inside later redMinus bluePlus blueMinus redOK : Prop}
    (hs : 0 < σ) (gap : σ ≤ |B - R|) (above : T₀ ≤ T)
    (outside : ¬inside → R < T ∧ B < T)
    (win : inside → Window T₀ R B later redMinus bluePlus redOK)
    (blue : (d = -1 ∧ (bluePlus → |B - T| < σ/4)) ∨
      (later ∧ d = T - B ∧ ¬blueMinus))
    (red : redOK → 0 ≤ T - R)
    (positive : 0 < T - R → 0 < d → d = T - B → blueMinus)
    (negative : 0 < T - R → d < 0 → B < R ∧ bluePlus)
    (horizontal : R < B → 0 < T - R → d = 0 → redMinus)
    (vertical : redOK → T - R = 0 → (0 < d → blueMinus) ∧ (d < 0 → bluePlus)) :
    False := by
  have rt : R ≤ T := by
    by_cases i : inside
    · rcases win i with low|high
      · exact low.1.le.trans above
      exact sub_nonneg.mp (red high.2.1)
    exact (outside i).1.le
  have vert (e : T = R) : (0 < d → blueMinus) ∧ (d < 0 → bluePlus) := by
    have i : inside := by_contra fun h => (outside h).1.ne e.symm
    have high := (win i).resolve_left fun low => (low.1.trans_le above).ne e.symm
    exact vertical high.2.1 (sub_eq_zero.mpr e)
  have minus (hd : d < 0) : bluePlus ∧ (B < R ∨ T = R) := by
    rcases rt.eq_or_lt with e|l
    · exact ⟨(vert e.symm).2 hd,.inr e.symm⟩
    obtain ⟨lt,p⟩ := negative (sub_pos.mpr l) hd
    exact ⟨p,.inl lt⟩
  rcases blue with ⟨hd,near⟩|⟨late,hd,avoid⟩
  · obtain ⟨p,m⟩ := minus (hd.trans_lt neg_one_lt_zero)
    obtain ⟨rb,rt'⟩ := (near_order hs (near p) gap).resolve_right fun h => rt.not_gt h.2
    exact m.elim rb.not_gt rt'.ne'
  rcases lt_or_ge B T with b|b
  · have p := hd.symm ▸ sub_pos.mpr b
    apply avoid
    rcases rt.eq_or_lt with eq|l
    · exact (vert eq.symm).1 p
    exact positive (sub_pos.mpr l) p hd
  have i : inside := by_contra fun h => b.not_gt (outside h).2
  have rb := lt_of_le_of_ne (rt.trans b) (sub_ne_zero.mp (abs_pos.mp (hs.trans_le gap))).symm
  have clear : ¬redMinus ∧ (T = R → ¬bluePlus) := by
    rcases win i with low|high
    · exact ⟨low.2,fun e => ((low.1.trans_le above).ne e.symm).elim⟩
    obtain ⟨a,c⟩ := (high.2.2.resolve_left (not_lt.mpr rb.le)).resolve_left (not_not.mpr late)
    exact ⟨a,fun _ => c⟩
  rcases b.eq_or_lt with eq|l
  · exact clear.1 (horizontal rb (sub_pos.mpr (rb.trans_eq eq.symm)) (hd.trans (sub_eq_zero.mpr eq)))
  obtain ⟨p,h⟩ := minus (hd.trans_lt (sub_neg.mpr l))
  exact clear.2 (h.resolve_left (not_lt.mpr rb.le)) p

end Tame.Ray.Box.Mixed.Sweep

end
