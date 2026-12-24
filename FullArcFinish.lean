module

public import FullArcRecovered
public import ArcSegmentLift
public import ArcNarrow
public import RearStation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 5 → ℝ} {q : Fin 6 → ℝ}

theorem Track.trefoil (h : Track A E rev m k z x q)
    (same : A.I = A.J) (full : FullArc K A.P A.I E a b) : Minor.HasCertificate K := by
  let u := finalTime rev a b
  let w := initialTime rev a b
  let p := projected rev q
  let y := liftedTime rev u p
  let g (j : Fin 5) (i : ℕ) := liftedTime rev u (x i) j
  let U := K.curve u
  let V := K.curve (y 4)
  let T := K.curve (y 1)
  have data (i) := (h.stage i).recovered same full
  have ends (i) : Arc.Ends K E.H E.d w u (g 4 i) := (data i).1
  have c (j) : Tendsto (g j) atTop (𝓝 (y j)) := h.lift_limit u j
  have cp (j) := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp h.recovery j)
  have front : U = K.curve (p 0) :=
    tendsto_nhds_unique tendsto_const_nhds ((cp 0).congr fun i => (data i).2.2.1.symm)
  have image (j) : K.curve (y j) = K.curve (p j) :=
    tendsto_nhds_unique ((K.continuous.tendsto _).comp (c j))
      ((cp j).congr fun i => ((data i).2.2.2.1 j).symm)
  have eu : U = K.curve (q 0) := by
    rw [front]
    cases rev
    · change K.curve (q 1 + 1) = _
      rw [K.periodic,h.collapsed]
    change K.curve (q 0 + 0) = _
    rw [add_zero]
  have ev : V = hit K q rev := by
    unfold V; rw [image]
    cases rev <;> change K.curve (_ + (0:ℝ)) = _ <;> rw [add_zero] <;> rfl
  have et : T = hit K q (!rev) := by
    unfold T; rw [image]
    cases rev <;> change K.curve (_ + (0:ℝ)) = _ <;> rw [add_zero] <;> rfl
  have hn : E.H ≠ 0 := by
    intro he
    have e := E.normalized
    rw [he,LinearMap.zero_apply] at e
    exact zero_ne_one e
  have on : E.H V = E.d := by
    have lim := ((E.H.continuous_of_finiteDimensional.comp K.continuous).tendsto _).comp (c 4)
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun i => (ends i).planeV.symm)
  have hz : E.H (V-U) = 0 := by
    rw [map_sub,on,show E.H U = E.d from (ends 0).planar _ right_mem_uIcc,sub_self]
  have ne : V-U ≠ 0 := by
    rw [ev,eu]
    obtain ⟨lo,mid,hi⟩ := h.gaps
    have far := (mid.trans_le h.straight.1).trans h.blue
    apply sub_ne_zero.mpr
    cases rev
    · exact (knot_distinct K lo (far.trans hi)).symm
    exact (knot_distinct K (lo.trans far) hi).symm
  obtain ⟨F,X,fv,xv,Y,hy,fy,xy⟩ := Arc.normal_axes hn ne hz
  have sep : ∀ R ∈ A.P, ∀ S ∈ A.P, F R = F S → X R = X S → R = S := by
    intro R hr S hs fr xr
    rw [E.plane] at hr hs
    obtain ⟨_,_,_,_,sep⟩ := Arc.axes (F := F.toLinearMap) (X := X.toLinearMap) hn hz hy xv
      (show 0 < X Y by rw [xy]; exact zero_lt_one) fv
    exact sep R S fr xr ((show E.H R = E.d from hr).trans (show E.H S = E.d from hs).symm)
  have eq := h.rear_stations (F := F.toLinearMap) (X := X.toLinearMap)
    (by rw [← ev,← eu]; exact fv) (by rw [← ev,← eu]; exact xv) sep
  rw [← eu,← et] at eq
  have ok (t) (mem : t ∈ uIcc (y 3) (y 2)) (zero : X (K.curve t - U) = 0) :
      0 < F (K.curve t - U) ∧ F (K.curve t - U) < F (T-U) := by
    obtain ⟨s,hs,e⟩ := segment_lift h.straight.1 front t mem
    rw [e] at zero ⊢
    exact eq.2 s hs zero
  have small : Tendsto (fun i => A.narrowBound (m i)) atTop (𝓝 0) :=
    A.narrowBound_zero.comp h.mono.tendsto_atTop
  let F' (i) := (F (K.curve (g 4 i)-U))⁻¹ • F
  let X' (i) := X - X (K.curve (g 4 i)-U) • F' i
  refine Arc.moving_unsigned (K := K) (u := u) (w := w) (H := E.H) (d := E.d)
    (c 3) (c 2) (c 1) (c 4) fv xv eq.1 ok ends (fun i => (data i).2.1) small
    (fun i => (data i).2.2.2.2.1) ?_
  filter_upwards [(Arc.moving_axes (K := K) (u := u) (c 4) fv xv).2.2] with i axes
  have yn : X' i Y = 1 := by
    simp [X',F',fy,xy]
  exact (data i).2.2.2.2.2 (X' i).toLinearMap Y hy yn axes.2

end
end Tame.Ray.Box.Common

end
