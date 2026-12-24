module

public import Intrexagon.PinnedCone
public import Intrexagon.JointExhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {V : Set ℝ} {u v : Z} {H : Set Z}

theorem ShortOrdinary.three (a : ShortOrdinary J K p L i l t r R) (s : Graph.CleanPlane J K p) :
    Graph.ThreeOn J K p (Icc L R) := by
  obtain ⟨m,n,rfl,rfl⟩ := a.bounds
  exact s.three m n

theorem JointData.short_available (h : JointData J K p L l t r R r f)
    (q : ShortOrdinary J K p L a l t r R) :
    Clearable f L l r R r (highErrors f (Ioo l r) (wings L l r R) (f r).2 (f r).1) := by
  rintro i ⟨⟨mi,j,mj,lt,e⟩,u,hi⟩ vi
  have k := h.frame.pieces
  have vr : r ∈ visits f (Icc L R) (f r).2 := ⟨h.joint.mem,rfl⟩
  have br : Icc L R ∈ 𝓝 r := Icc_mem_nhds (h.frame.left.trans h.frame.gap) h.frame.right
  have bi : Icc L R ∈ 𝓝 i := mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first
  have ir : Bond J K p r i := by
    refine ⟨h.target.live r vr.1,h.target.live i vi.1,?_,?_⟩
    · rw [← (h.original.view vr).here vr.1,← (h.original.view vi).here vi.1,u]
    rw [h.original.here vr,h.original.here vi] at hi
    exact hi
  have nr : ordinate J K p r ≠ 0 :=
    (congrArg Prod.snd ((h.original.view vr).here vr.1).symm).trans_ne h.nz
  have g := h.traces i mi j mj lt e
  have v : ∀ᶠ y in 𝓝 i, y ∈ Ioo l r ∧ alt J K p r < alt J K p y :=
    inter_mem (isOpen_Ioo.mem_nhds mi) ((alt_ct ir.high).eventually (lt_mem_nhds ir.lt))
  obtain ⟨A,C,⟨mA,mC⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp v
  obtain ⟨d,ad,di⟩ := exists_between mA
  obtain ⟨z,iz,zc⟩ := exists_between mC
  have inc (y) (m : y ∈ Icc d z) := sub (show y ∈ Ioo A C from
    ⟨ad.trans_le m.1,m.2.trans_lt zc⟩)
  have dc := di.trans iz
  have sub' : Icc d z ⊆ Icc L R := fun _ m => k.first (inc _ m).1
  let H := body J K p d z
  have cv : Convex ℝ H := convex_convexHull ℝ _
  have big := h.dust.thick h.survey.lines g.aligned g.off g.weak
    (show i ∈ Ioo d z from ⟨di,iz⟩) (h.target.small (sub' (left_mem_Icc.mpr dc.le)).1
      (sub' (right_mem_Icc.mpr dc.le)).2) (fun _ m => h.target.live _ (sub' m))
  have cover : ∀ᶠ s in 𝓝 i, proj J K p s ∈ H :=
    (eventually_mem_set.mpr (Icc_mem_nhds di iz)).mono fun _ m => in_body _ _ _ m
  have guard : ∀ᶠ y in 𝓝[>] r, proj J K p y ∉ interior H := by
    obtain ⟨j,m,d0⟩ := isCompact_Icc.exists_isMinOn ⟨d,left_mem_Icc.mpr dc.le⟩
      (h.target.cont_alt.mono sub')
    filter_upwards [Ioc_mem_nhdsGT h.frame.right,mem_nhdsWithin_of_mem_nhds
      ((alt_ct ir.low).eventually (gt_mem_nhds (inc _ m).2))]
      with y my ly using (q.guard_right nr).side _ _ dc
        (fun _ m => Ioo_subset_Icc_self (inc _ m).1) y my (fun _ n => ly.trans_le (d0 n))
  have or := h.original.view vr
  have oi := h.original.view vi
  unfold SameView at or oi
  rw [nhdsWithin_eq_nhds.mpr br] at or
  rw [nhdsWithin_eq_nhds.mpr bi] at oi
  have guard' : ∀ᶠ j in 𝓝[>] r, (f j).2 ∉ interior H := by
    filter_upwards [or.filter_mono nhdsWithin_le_nhds,guard] with j e n
    exact e.symm ▸ n
  have near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H := by
    filter_upwards [oi,cover] with j e n using e.symm ▸ n
  have esc (x) (mx : x ∈ visits f (Icc L R) (f r).2) (l0 : (f x).1 < (f r).1) :
      ∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∉ H := by
    have xr : Bond J K p x r := by
      refine ⟨h.target.live x mx.1,ir.low,?_,?_⟩
      · rw [← (h.original.view mx).here mx.1,← (h.original.view vr).here vr.1,mx.2]
      rw [h.original.here mx,h.original.here vr] at l0
      exact l0
    by_contra no
    refine q.three h.dust mx.1 ir xr nr cv big cover ?_ guard
    filter_upwards [h.original.view mx,not_frequently.mp no] with j w v
    exact w ▸ not_not.mp v
  obtain ⟨V,n,p⟩ := h.pin_cone mi u hi cv big guard' near esc
  exact ⟨V,n,h.pin_available h.joint p⟩

end
end Tame.Level

end
