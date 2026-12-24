module

public import Intrexagon.StraddleLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Filter Topology Set Placed Support Level
noncomputable section

variable {K : Knot} {t : ℝ}

theorem reverse_curve (K : Knot) (u : ℝ) : K.back.curve u = K.curve (backwards u) := by
  rw [← K.periodic (backwards u),back_add_one]
  rfl

theorem BoxAt.back (b : BoxAt K t) : BoxAt K.back (backwards t) := by
  intro ε pos
  obtain ⟨H,a,c,ap,l,r,k,size,hit⟩ := b ε pos
  refine ⟨H,backwards c,backwards a,ap,back_order r,back_order l,back_span.mpr k,?_,?_⟩
  · rw [back_point]; exact size
  rintro u ⟨cu,uc⟩
  rw [reverse_curve]
  have y : backwards u ≤ c := sub_le_comm.mp cu
  have e : backwards c < u ↔ backwards u < c := sub_lt_comm
  have d : u < backwards a ↔ a < backwards u := lt_sub_comm
  have q : u ≤ backwards a ↔ a ≤ backwards u := le_sub_comm
  rw [e,d,q]
  by_cases au : a ≤ backwards u
  · obtain ⟨o,s⟩ := hit _ ⟨au,y.trans_lt k⟩
    rw [o,s]
    exact ⟨and_comm,iff_of_true y au⟩
  have z : c < backwards u+1 := by rwa [back_add_one,← neg_lt_neg_iff,neg_neg,← back_add_one]
  obtain ⟨o,s⟩ := hit _ ⟨(l.trans r).le.trans z.le,add_lt_add_left (lt_of_not_ge au) 1⟩
  rw [← K.periodic (backwards u),o,s]
  simp [z.not_ge,z.asymm,au,not_lt.mpr (le_of_not_ge au)]

theorem box_back_iff : BoxAt K.back (backwards t) ↔ BoxAt K t := by
  refine ⟨fun h => ?_,BoxAt.back⟩
  simpa only [back_twice,back_back] using h.back

end
end Tame.View

namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section
variable {J : Camera} {K : Knot} {p i j t : ℝ} {m : Mode}

def reversePair (w : ℝ × ℝ) := (backwards w.2,backwards w.1)

theorem reverse_continuous : Continuous reversePair :=
  (continuous_const.sub continuous_snd).prodMk (continuous_const.sub continuous_fst)

theorem reverse_near : Tendsto reversePair (𝓝 (i,j)) (𝓝 (backwards j,backwards i)) :=
  reverse_continuous.tendsto _

end
end Tame.Level

end
