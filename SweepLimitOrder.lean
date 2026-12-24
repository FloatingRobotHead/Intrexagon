module

public import SweepThresholdCoherent
public import SweepLimitCross
public import ArcLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.axis_contact (c : Coherent A E rev P r v u)
    {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev)) :
    ∃ w g : ℝ, uIcc w g ⊆ uIcc (u 2) (u 3) ∧ AxisContact K.curve l X P w g 0 := by
  obtain ⟨⟨⟨_,⟨w,hw,rfl⟩,neg⟩,_,⟨g,hg,rfl⟩,pos⟩,behind⟩ := c.behind hl ax hd
  have sub : uIcc w g ⊆ uIcc (u 2) (u 3) := uIcc_subset_uIcc hw hg
  exact ⟨w,g,sub,mem_uIoo_of_lt neg pos,fun f hf =>
    behind _ ⟨f,sub hf,rfl⟩⟩

theorem Coherent.gaps (c : Coherent A E rev P r v u) :
    (if rev then u 0 < u 1 else u 1 < u 0) ∧
    (if rev then u 1 < u 2 else u 2 < u 1) ∧
    (if rev then u 2 ≤ u 3 else u 3 ≤ u 2) ∧
    (if rev then u 3 < u 4 ∧ u 4 < u 5 else u 5 < u 4 ∧ u 4 < u 3) ∧
    (if rev then u 5 < u 0 + 1 else u 0 < u 5 + 1) := by
  obtain ⟨a,q,g,t⟩ := c.contacts
  have left : u 0 ≠ u 1 := by
    intro h
    rw [h,q] at a
    exact smul_ne_zero (zero_lt_one.trans (r.order.1.trans r.order.2.1)).ne' r.nonzero
      (add_eq_left.mp a)
  have right : u 4 ≠ u 5 := by
    intro h
    rw [h,t,r.fixed_position c.fixed] at g
    exact (r.order.2.1.trans r.order.2.2).ne
      (smul_left_injective ℝ r.nonzero (add_left_cancel g))
  have edge : K.curve (u 0) ≠ K.curve (u 5) := by
    rw [a,t,r.fixed_position c.fixed]
    exact fun e => smul_ne_zero (zero_lt_one.trans r.order.1).ne' r.nonzero
      (add_eq_left.mp e.symm)
  have ord := order_limit (rev := rev) c.cv c.ord
  cases rev
  · have d : Antitone u := ord.1
    exact ⟨(d (by decide)).lt_of_ne left.symm,(d (by decide)).lt_of_ne c.rear.left.symm,
      d (by decide),⟨(d (by decide)).lt_of_ne right.symm,(d (by decide)).lt_of_ne c.rear.right.symm⟩,
      ord.2.lt_of_ne (fun e => edge ((congrArg K.curve e).trans (K.periodic _)))⟩
  have d : Monotone u := ord.1
  exact ⟨(d (by decide)).lt_of_ne left,(d (by decide)).lt_of_ne c.rear.left,
    d (by decide),⟨(d (by decide)).lt_of_ne c.rear.right,(d (by decide)).lt_of_ne right⟩,
    ord.2.lt_of_ne (fun e => edge ((K.periodic _).symm.trans (congrArg K.curve e.symm)))⟩

theorem Coherent.fixed_end (c : Coherent A E rev P r v u) : ∀ᶠ n in atTop, v n 5 = u 5 := by
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp c.cv 5) _ zero_lt_one] with n h
  have eq := (c.t n).trans c.contacts.2.2.2.symm
  rw [Real.dist_eq,abs_sub_lt_iff] at h
  exact knot_eq_of_close K eq (sub_lt_iff_lt_add'.mp h.1) (sub_lt_iff_lt_add'.mp h.2)

theorem Coherent.insert_rear (c : Coherent A E rev P r v u) {a q b : ℝ}
    (wrap : if rev then u 5 < a+1 else a < u 5+1) (start : if rev then a < q else q < a)
    (next : if rev then q < u 2 else u 2 < q)
    (last : if rev then u 3 < b ∧ b < u 5 else u 5 < b ∧ b < u 3)
    (f : ℝ) (hf : f ∈ uIcc (u 2) (u 3)) : FiveOrder ![a,q,f,b,u 5] := by
  have gaps := c.gaps
  cases rev
  · rw [uIcc_of_ge gaps.2.2.1] at hf
    exact FiveOrder.backward start (hf.2.trans_lt next)
      (last.2.trans_le hf.1) last.1 wrap
  rw [uIcc_of_le gaps.2.2.1] at hf
  exact FiveOrder.forward start (next.trans_le hf.1)
    (hf.2.trans_lt last.1) last.2 wrap

theorem Coherent.positions (c : Coherent A E rev P r v u) :
    ∀ᶠ i in atTop, (if rev then u 5 < v i 1 + 1 else v i 1 < u 5 + 1) ∧
      (if rev then v i 1 < u 2 else u 2 < v i 1) ∧
      (if rev then u 3 < v i 4 ∧ v i 4 < u 5 else u 5 < v i 4 ∧ v i 4 < u 3) ∧
      v i 5 = u 5 := by
  have a := tendsto_pi_nhds.mp c.cv 1
  have b := tendsto_pi_nhds.mp c.cv 4
  have h := c.gaps
  cases rev
  · exact (a.eventually_lt_const (h.1.trans h.2.2.2.2)).and
      ((a.eventually_const_lt h.2.1).and
        (((b.eventually_const_lt h.2.2.2.1.1).and (b.eventually_lt_const h.2.2.2.1.2)).and c.fixed_end))
  exact ((a.add_const 1).eventually_const_lt (h.2.2.2.2.trans (add_lt_add_left h.1 1))).and
    ((a.eventually_lt_const h.2.1).and
      (((b.eventually_const_lt h.2.2.2.1.1).and (b.eventually_lt_const h.2.2.2.1.2)).and c.fixed_end))

theorem Coherent.wrap (c : Coherent A E rev P r v u) :
    if rev then u 5 < u 1 + 1 else u 1 < u 5 + 1 := by
  have h := c.gaps
  cases rev
  · exact h.1.trans h.2.2.2.2
  exact h.2.2.2.2.trans (add_lt_add_left h.1 1)

theorem Coherent.rear_order (c : Coherent A E rev P r v u) :
    ∃ B ∈ 𝓝 (u 0), ∀ᶠ i in atTop, ∀ a ∈ B, ∀ q ∈ uIcc (u 1) (v i 1),
      ∀ f ∈ uIcc (u 2) (u 3), FiveOrder ![a,q,f,v i 4,v i 5] := by
  have cv (j) := tendsto_pi_nhds.mp c.cv j
  have gaps := c.gaps
  cases rev
  · obtain ⟨s,l,r⟩ := exists_between gaps.1
    have q := Ioo_mem_nhds gaps.2.1 l
    refine ⟨_,Ioo_mem_nhds r gaps.2.2.2.2,?_⟩
    filter_upwards [c.positions,(cv 1).eventually (eventually_mem_set.mpr q)] with i p hi a ha b hb
    have z := ordConnected_Ioo.uIcc_subset (mem_of_mem_nhds q) hi hb
    rw [p.2.2.2]
    exact c.insert_rear ha.2 (z.2.trans ha.1) z.1 p.2.2.1
  obtain ⟨s,l,r⟩ := exists_between gaps.1
  have q := Ioo_mem_nhds r gaps.2.1
  refine ⟨_,Ioo_mem_nhds (sub_lt_iff_lt_add.mpr gaps.2.2.2.2) l,?_⟩
  filter_upwards [c.positions,(cv 1).eventually (eventually_mem_set.mpr q)] with i p hi a ha b hb
  have z := ordConnected_Ioo.uIcc_subset (mem_of_mem_nhds q) hi hb
  rw [p.2.2.2]
  exact c.insert_rear (sub_lt_iff_lt_add.mp ha.1) (ha.2.trans z.1) z.2 p.2.2.1

theorem Coherent.stations (c : Coherent A E rev P r v u) {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0) :
    X (K.curve (u 1)-P) = 0 ∧ X (K.curve (u 4)-P) = 0 ∧
      0 < l (K.curve (u 1)-P) ∧ l (K.curve (u 1)-P) < l (K.curve (u 4)-P) := by
  let U := longitudinal r.A r.W r.Z p
  have rel (j : ℝ) : r.A + j • U - P = (j-r.a) • U := by
    rw [r.fixed_position c.fixed]
    exact (add_sub_add_left_eq_sub _ _ _).trans (sub_smul _ _ _).symm
  obtain ⟨_,vq,vg,_⟩ := c.contacts
  rw [vq,vg,rel,rel,map_smul,map_smul,map_smul,map_smul,ax,smul_zero,smul_zero]
  exact ⟨rfl,rfl,mul_pos (sub_pos.mpr r.order.2.1) hl,
    mul_lt_mul_of_pos_right (sub_lt_sub_right r.order.2.2 _) hl⟩

end
end Tame.Ray.Box.Mixed.Sweep

end
