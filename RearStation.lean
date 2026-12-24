module

public import FullArcLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 5 → ℝ} {q : Fin 6 → ℝ}

private theorem rear_constant {l : LineParam} {B C : Space}
    (on : B ∈ through K l) (endpt : C ∈ through K l) (ne : B ≠ C)
    (F : Space →ₗ[ℝ] ℝ) (eq : F B = F C) :
    ∀ R ∈ through K l, F R = F B := by
  intro R hr
  have line : axisLine B (C-B) = through K l :=
    chord_line (A := K.curve l.1) (V := l.2) on endpt ne
  rw [← line] at hr
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hr
  apply sub_eq_zero.mp
  rw [← map_sub,← ht,map_smul,map_sub,eq,sub_self,smul_zero]

theorem Track.gaps (h : Track A E rev m k z x q) :
    q 0 < q 2 ∧ q 2 < q 3 ∧ q 5 < q 0 + 1 := by
  have step (i : ℕ) :
      let t := A.clock6 (z i)
      (A.R 0).σ ≤ t 2 - t 0 ∧ (A.R 0).σ ≤ t 3 - t 2 ∧ (A.R 0).σ ≤ t 0 + 1 - t 5 := by
    rw [← (A.control.common (cell (m i) 0 (k i))).2.1]
    obtain ⟨h₁,h₂,_,h₄⟩ := ((A.control.marked _).reg.real (z i).val (z i).property).gaps
    refine ⟨?_,?_,?_⟩ <;> dsimp [ScaleArray.clock6,timesOf,Split.orderedTimes,Split.six] <;> linarith
  have c (j) := tendsto_pi_nhds.mp h.clock j
  have hp := A.control.pos.2.1
  exact ⟨sub_pos.mp (hp.trans_le (ge_of_tendsto' ((c 2).sub (c 0)) fun i => (step i).1)),
    sub_pos.mp (hp.trans_le (ge_of_tendsto' ((c 3).sub (c 2)) fun i => (step i).2.1)),
    sub_pos.mp (hp.trans_le (ge_of_tendsto' (((c 0).add_const 1).sub (c 5))
      fun i => (step i).2.2))⟩

theorem Track.rear_stations (h : Track A E rev m k z x q)
    {F X : Space →ₗ[ℝ] ℝ}
    (fv : F (hit K q rev-K.curve (q 0)) = 1)
    (xv : X (hit K q rev-K.curve (q 0)) = 0)
    (sep : ∀ R ∈ A.P, ∀ S ∈ A.P, F R = F S → X R = X S → R = S) :
    F (hit K q (!rev)-K.curve (q 0)) < 1 ∧
    ∀ s ∈ Icc (q 3) (q 4), X (K.curve s - K.curve (q 0)) = 0 →
      F (K.curve s - K.curve (q 0)) ∈
        Ioo 0 (F (hit K q (!rev)-K.curve (q 0))) := by
  let U := K.curve (q 0)
  let W := K.curve (q 3)
  let T := hit K q (!rev)
  have cv (j) : Tendsto (fun i => K.curve (A.clock6 (z i) j)) atTop (𝓝 (K.curve (q j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp h.clock j)
  have plane (j) : K.curve (q j) ∈ A.P := by
    apply (listed_closed A.pin.listed).mem_of_tendsto (cv j)
    refine Eventually.of_forall (fun i => ?_)
    have base : (A.test (m i) 0 (k i)).base (z i) ∈ connectedComponent (A.b (cell (m i) 0 (k i))) := by
      have mark := (h.stage i).marked
      cases rev <;> exact mark.1.1
    exact ((A.pin.universal _ E).1 (z i) base).1 j
  obtain ⟨d,f,hd,hf,_,td,vf⟩ := ray_limits (z := z) h.mono.tendsto_atTop
    (fun i => (h.stage i).precise) (fun i => (h.stage i).far) h.clock
  have eqT : T = K.curve (q (if rev then 2 else 5)) := by cases rev <;> rfl
  have hitT : T ∈ A.P := eqT.symm ▸ plane _
  have hitU : U ∈ A.P := plane 0
  have fp := zero_lt_one.trans (hd.trans hf)
  change F (hit K q rev-U) = 1 at fv
  change X (hit K q rev-U) = 0 at xv
  change hit K q rev = U + f • (W-U) at vf
  change T = U + d • (W-U) at td
  rw [vf,add_sub_cancel_left,map_smul,smul_eq_mul] at fv xv
  have fw : 0 < F (W-U) := pos_of_mul_pos_right (fv.trans_gt zero_lt_one) fp.le
  constructor
  · change F (T-U) < 1
    rw [td,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact (mul_lt_mul_of_pos_right hf fw).trans_eq fv
  have xw : X (W-U) = 0 := (mul_eq_zero.mp xv).resolve_left fp.ne'
  have xt : X (T-U) = 0 := by rw [td,add_sub_cancel_left,map_smul,xw,smul_zero]
  have ft : F (W-U) < F (T-U) := by
    rw [td,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact lt_mul_of_one_lt_left fw hd
  obtain ⟨lo,mid,hi⟩ := h.gaps
  obtain ⟨le,straight⟩ := h.straight
  have distinct (s) (hs : s ∈ Icc (q 3) (q 4)) : K.curve s ≠ U ∧ K.curve s ≠ T := by
    have a := (lo.trans mid).trans_le hs.1
    have b := hs.2.trans_lt h.blue
    rw [eqT]
    refine ⟨(knot_distinct K a (b.trans hi)).symm,?_⟩
    cases rev
    · exact knot_distinct K b (hi.trans (add_lt_add_left a _))
    exact (knot_distinct K (mid.trans_le hs.1) (by linarith)).symm
  intro s hs zero
  change F (K.curve s-U) ∈ Ioo 0 (F (T-U))
  change X (K.curve s-U) = 0 at zero
  rcases hs.1.eq_or_lt with eq|lt
  · rw [← eq]; exact ⟨fw,ft⟩
  obtain ⟨l,line⟩ := straight (lt.trans_le hs.2)
  have w := line _ ⟨le_rfl,le⟩
  have z' := line _ ⟨le,le_rfl⟩
  have ne (r) (hr : q 3 < r) (rb : r ≤ q 4) : W ≠ K.curve r :=
    knot_distinct K hr (by linarith [h.blue])
  have eqH (j) : E.H (K.curve (q j)) = E.d := by
    have mem := plane j
    rw [E.plane] at mem
    exact mem
  have onH := rear_constant w z' (ne _ (lt.trans_le hs.2) le_rfl) E.H
    ((eqH 3).trans (eqH 4).symm)
  rw [map_sub,sub_eq_zero] at xw zero xt
  have onX := rear_constant w (line _ hs) (ne _ lt hs.2) X (xw.trans zero.symm)
  have exclude (t) (ht : t ∈ Icc (q 3) s) :
      F (K.curve t-U) ≠ 0 ∧ F (K.curve t-U) ≠ F (T-U) := by
    have ht' : t ∈ Icc (q 3) (q 4) := ⟨ht.1,ht.2.trans hs.2⟩
    have mem : K.curve t ∈ A.P := by
      rw [E.plane]; exact (onH _ (line _ ht')).trans (eqH 3)
    have axial := (onX _ (line _ ht')).trans xw
    rw [map_sub,map_sub]
    exact ⟨fun eq => (distinct _ ht').1 (sep _ mem _ hitU (sub_eq_zero.mp eq) axial),
      fun eq => (distinct _ ht').2 (sep _ mem _ hitT (sub_left_inj.mp eq) (axial.trans xt.symm))⟩
  have cf : Continuous (fun t => F (K.curve t-U)) :=
    F.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  constructor
  · by_contra! bad
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' lt.le cf.continuousOn (show (0:ℝ) ∈
      Icc (F (K.curve s-U)) (F (K.curve (q 3)-U)) from ⟨bad,fw.le⟩)
    exact (exclude _ ht).1 eq
  by_contra! bad
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc lt.le cf.continuousOn (show F (T-U) ∈
    Icc (F (K.curve (q 3)-U)) (F (K.curve s-U)) from ⟨ft.le,bad⟩)
  exact (exclude _ ht).2 eq

end
end Tame.Ray.Box.Common

end
