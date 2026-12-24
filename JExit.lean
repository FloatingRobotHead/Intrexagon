module

public import JAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.eventually_outside (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    {l X : Space →ₗ[ℝ] ℝ} (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev)) :
    ∀ᶠ i in atTop, (z (r.φ i)).V ∉ A.J := by
  simp only [← c.q]
  by_cases lim : K.curve (u 1) ∈ A.J
  case neg =>
    exact ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)).eventually
      (A.right_closed.isOpen_compl.eventually_mem lim)
  obtain ⟨ha,hg,hV,hVT⟩ := c.stations hl ax
  obtain ⟨ct,cb⟩ := station_limits (K := K) (tendsto_pi_nhds.mp c.cv 4) hg (hV.trans hVT)
  obtain ⟨w,g,sub,axis⟩ := c.axis_contact hl ax hd
  have neg := neg_lt_zero.mpr (mul_pos (zero_lt_one.trans r.order.1) hl)
  have cross := axis.cuts (y := id) K.continuous tendsto_id tendsto_const_nhds ct cb (hV.trans hVT)
  obtain ⟨y,⟨lower,hy⟩,cuts⟩ :=
    ((show ∀ᶠ y in 𝓝[<] (0:ℝ), y ∈ Ioo _ 0 from Ioo_mem_nhdsLT neg).and
      (cross.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m,vm,mt⟩ := exists_between hVT
  have cv : Continuous (fun f => l (K.curve f-P)) :=
    l.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  have near := tendsto_smallSets_iff.mp
    (tendsto_const_nhds.uIcc (tendsto_pi_nhds.mp c.cv 1)) _ ((cv.tendsto _) (Ioo_mem_nhds hV vm))
  have same := r.tracks.same_side l X hl r.order.1.le r.order.2.1 r.order.2.2 ax hd
  have left := (r.tracks.anchor_long l).eventually_lt_const lower
  have flat := (tendsto_pi_nhds.mp c.cv 0).eventually (c.flat_anchor mix no hl ax hd).1
  filter_upwards [same,left,flat,c.shrinking_signs mix lim,cuts,near,ct.eventually_const_lt mt]
    with i hs lo line signs hit bounds hi on
  have zero := line (by rw [c.a]; exact c.anchors _)
  rw [c.fixed,← c.a,← c.q,← c.g] at hs
  rw [c.fixed,← c.a] at lo
  have pos := pos_of_mul_neg_left ((sub_pos.mp hs.2.2.2.1).trans_eq zero) hs.1.le
  obtain ⟨a,hq,hyv,hv,ht,slice⟩ :=
    negative_station K.continuous hy pos (fun f hf => by
      have h : l (K.curve f-P) ∈ Ioo 0 m := bounds hf
      exact ⟨h.1,h.2.trans hi⟩) ha ((lt_div_iff₀ hs.2.1).mp hs.2.2.2.2)
  obtain ⟨f,hf,cut⟩ := hit
  have sg := signs on a hq f (sub hf)
  have negA := lo.trans hy
  apply no
  refine sg.trefoil (L := l) (X := X) (u := y / l (K.curve (v i 0)-P)) (y := y) (z := 0)
    (c.t i) ⟨div_pos_of_neg_of_neg hy negA,(div_lt_iff_of_neg negA).mpr (by simpa using lo)⟩
    (div_mul_cancel₀ _ negA.ne) (by rw [zero,mul_zero]) cut hyv hv ht slice

end
end Tame.Ray.Box.Mixed.Sweep

end
