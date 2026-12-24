module

public import ArmBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

structure Gap (h : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous h
  lt : a < b
  left : ∀ᶠ x in 𝓝 a, x ≤ a → h x = 0
  right : ∀ᶠ x in 𝓝 b, b ≤ x → h x = 0
  negative : ∃ᶠ x in 𝓝 a, x ∈ Ioo a b ∧ h x < 0
  positive : ∃ᶠ x in 𝓝 b, x ∈ Ioo a b ∧ 0 < h x

namespace Gap
variable {a b : ℝ} {h : ℝ → ℝ} (g : Gap h a b)
include g

theorem relative {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᶠ s in 𝓝 t, h s ≠ 0 → s ∈ Ioo a b := by
  have left : ∀ᶠ s in 𝓝 t, h s ≠ 0 → a < s := by
    rcases ht.1.eq_or_lt with e|lt
    · subst t
      exact g.left.mono fun _ zero non => lt_of_not_ge fun le => non (zero le)
    exact (lt_mem_nhds lt).mono fun _ x _ => x
  have right : ∀ᶠ s in 𝓝 t, h s ≠ 0 → s < b := by
    rcases ht.2.eq_or_lt with e|lt
    · subst t
      exact g.right.mono fun _ zero non => lt_of_not_ge fun le => non (zero le)
    exact (gt_mem_nhds lt).mono fun _ x _ => x
  exact (left.and right).mono fun _ f ne => ⟨f.1 ne,f.2 ne⟩

end Gap

variable {K : Knot} {P I J : Set Space}

theorem gap_of_markers (hp : IsClosed P) (E : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J)
    {a b : ℝ} (lt : a < b) (ha : K.curve a ∈ I) (hb : K.curve b ∈ J)
    (neg : ∃ᶠ t in 𝓝 a, t ∈ Ioo a b ∧ E.H (K.curve t) < E.d)
    (pos : ∃ᶠ t in 𝓝 b, t ∈ Ioo a b ∧ E.d < E.H (K.curve t)) :
    Gap (fun t => E.H (K.curve t) - E.d) a b := by
  have flat {L : Set Space} (s : SectionInterval K P L) {t} (ht : K.curve t ∈ L) :
      E.H (K.curve t) = E.d := by
    have on := s.on_plane ht
    rw [E.plane] at on
    exact on
  refine ⟨(E.H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const,
    lt,?_,?_,neg.mono (fun _ u => ⟨u.1,sub_neg.mpr u.2⟩),
    pos.mono (fun _ u => ⟨u.1,sub_pos.mpr u.2⟩)⟩
  · rcases si.one_flat_side hp ha with low|high
    · exact low.mono fun _ h le => sub_eq_zero.mpr (flat si (h le))
    obtain ⟨t,⟨ht,below⟩,inside⟩ := (neg.and_eventually high).exists
    exact (below.ne (flat si (inside ht.1.le))).elim
  rcases sj.one_flat_side hp hb with low|high
  · obtain ⟨t,⟨ht,above⟩,inside⟩ := (pos.and_eventually low).exists
    exact (above.ne' (flat sj (inside ht.2.le))).elim
  exact high.mono fun _ h le => sub_eq_zero.mpr (flat sj (h le))

end
end Tame.Ray.Box.Mixed

end
