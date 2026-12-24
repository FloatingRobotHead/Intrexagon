module

public import AlternatingArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions
open Set Topology Filter Ray Box
open scoped RealInnerProductSpace

private theorem period_boxes {a b c d : ℝ} (ord : a < b ∧ b < c ∧ c < d ∧ d < a+1) :
    ∃ IA ∈ 𝓝 a, ∃ IB ∈ 𝓝 b, ∃ IC ∈ 𝓝 c, ∃ ID ∈ 𝓝 d,
      ∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
        A < B ∧ B < C ∧ C < D ∧ D < A+1 := by
  obtain ⟨p, ap, pb⟩ := exists_between ord.1
  obtain ⟨q, bq, qc⟩ := exists_between ord.2.1
  obtain ⟨r, cr, rd⟩ := exists_between ord.2.2.1
  obtain ⟨s, ds, sa⟩ := exists_between ord.2.2.2
  refine ⟨_, Ioo_mem_nhds (sub_lt_iff_lt_add.mpr sa) ap, _, Ioo_mem_nhds pb bq,
    _, Ioo_mem_nhds qc cr, _, Ioo_mem_nhds rd ds, ?_⟩
  intro A ha B hb C hc D hd
  exact ⟨ha.2.trans hb.1, hb.2.trans hc.1, hc.2.trans hd.1,
    hd.2.trans (sub_lt_iff_lt_add.mp ha.1)⟩

theorem separated_bands {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {z : FullBase τ} (h : ForwardTuple K hw hs z) :
    let a := clock w z.1 0
    let c := clock w z.1 2
    ∃ L : Space →ₗ[ℝ] ℝ, ∃ (l m n : ℝ) (i : Bool),
      ∃ IA ∈ 𝓝 a, ∃ IB ∈ 𝓝 (hitTime z i), ∃ IC ∈ 𝓝 c, ∃ ID ∈ 𝓝 (hitTime z (!i)),
        (∀ A ∈ IA, L (K.curve A) < l) ∧
        (∀ C ∈ IC, l < L (K.curve C) ∧ L (K.curve C) < m) ∧
        (∀ B ∈ IB, m < L (K.curve B) ∧ L (K.curve B) < n) ∧
        (∀ D ∈ ID, n < L (K.curve D)) ∧
        (∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
          if !i then A < B ∧ B < C ∧ C < D ∧ D < A+1
          else A < D ∧ D < C ∧ C < B ∧ B < A+1) := by
  intro a c
  let L := innerₗ Space (vertices K w z.1 2 - vertices K w z.1 0)
  have hac : L (K.curve a) < L (K.curve c) := h.forget.projection.1
  have front (i : Bool) : L (K.curve c) < L (K.curve (hitTime z i)) := by
    rw [← sub_pos,← map_sub]
    change 0 < ⟪vertices K w z.1 2 - vertices K w z.1 0, K.curve (hitTime z i) - K.curve c⟫
    rw [real_inner_comm]
    cases i
    · exact h.2.2.2.2.1
    exact h.2.2.2.2.2
  let u := hitTime z false
  let v := hitTime z true
  have au : a < u := h.1 (by decide : (0:Fin 6) < 2)
  have va : v < a+1 := h.2.1
  have ne : L (K.curve u) ≠ L (K.curve v) := fun e =>
    knot_distinct K (h.1 (by decide : (2:Fin 6) < 5)) (va.trans (add_lt_add_left au 1))
      (h.forget.projection.2 (h.2.2.2.1 2) (h.2.2.2.1 5) e)
  obtain ⟨IA,ha,IU,hu,IC,hc,IV,hv,ord⟩ := period_boxes (a := a) (b := u) (c := c) (d := v)
    ⟨au,h.1 (by decide : (2:Fin 6) < 3),h.1 (by decide : (3:Fin 6) < 5),va⟩
  have choice : ∃ i, L (K.curve (hitTime z i)) < L (K.curve (hitTime z (!i))) ∧
      ∃ IB ∈ 𝓝 (hitTime z i), ∃ ID ∈ 𝓝 (hitTime z (!i)),
        ∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
          if !i then A < B ∧ B < C ∧ C < D ∧ D < A+1
          else A < D ∧ D < C ∧ C < B ∧ B < A+1 := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨false,lt,IU,hu,IV,hv,ord⟩
    exact ⟨true,gt,IV,hv,IU,hu,fun A i B j C k D r => ord A i D r C k B j⟩
  obtain ⟨i,hbd,IB,hb,ID,hd,order⟩ := choice
  obtain ⟨l, al, lc⟩ := exists_between hac
  obtain ⟨m, cm, mb⟩ := exists_between (front i)
  obtain ⟨n, bn, nd⟩ := exists_between hbd
  have cf := L.continuous_of_finiteDimensional.comp K.continuous
  refine ⟨L, l, m, n, i,
    _, inter_mem ha (cf.continuousAt.preimage_mem_nhds (Iio_mem_nhds al)),
    _, inter_mem hb (cf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds mb bn)),
    _, inter_mem hc (cf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds lc cm)),
    _, inter_mem hd (cf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds nd)),
    fun _ i => i.2, fun _ k => k.2, fun _ j => j.2, fun _ l => l.2, ?_⟩
  exact fun A i B j C k D r => order A i.1 B j.1 C k.1 D r.1

end Tame.Directions

end
