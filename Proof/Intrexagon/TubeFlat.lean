module

public import Intrexagon.LocalFlat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F : Domain → R3} {S : Set R3} {x y : R3}
  {u v z : Plane} {s t : T} {a b r : ℝ}

structure Lining (F : Domain → R3) : Prop where
  cont : ContinuousOn F Tube
  inj : InjOn F Tube
  opened : IsOpen (F '' OpenTube)
  pl : WrapPL F

theorem InSpace.lining {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {I O L P : Set Sphere}
    {d e : Plane → R3} {M : Set R3} (p : InSpace R E F)
    (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e r) : Lining F := by
  have w : EqOn (E ∘ R) (OnePoint.some ∘ F) Tube := fun _ h => p.agrees _ h
  refine ⟨OnePoint.isOpenEmbedding_coe.toIsInducing.continuousOn_iff.mpr
    ((E.continuous.comp_continuousOn c.fit.cont).congr w.symm),?_,?_,p.wrap⟩
  · exact fun x i y j h => c.fit.inj i j (E.injective (by rw [p.agrees _ i,p.agrees _ j,h]))
  rw [OnePoint.isOpenEmbedding_coe.isOpen_iff_image_isOpen, ← image_comp,
    ← (w.mono open_tube).image_eq, image_comp]
  exact E.isOpenMap _ (q.opened c)

theorem angles_range : range (angles F) = F '' skin := by
  refine Subset.antisymm (range_subset_iff.mpr fun x => mem_image_of_mem F
    (show (x.1,rim x.2) ∈ skin from rim_norm _)) ?_
  rintro _ ⟨⟨s,z⟩,h,rfl⟩
  obtain ⟨t,rfl⟩ := edge_iff.mpr (show ‖z‖ = 1 from h)
  exact ⟨(s,t),rfl⟩

theorem Lining.param (p : Lining F) : IsClosedEmbedding (angles F) := by
  have c : Continuous (angles F) := p.cont.comp_continuous
    (continuous_fst.prodMk (rim_cont.comp continuous_snd)) (fun x => (rim_norm x.2).le)
  apply c.isClosedEmbedding
  intro x y e
  have h : (x.1,rim x.2) = (y.1,rim y.2) := p.inj (rim_norm _).le (rim_norm _).le e
  exact Prod.ext (congrArg (Prod.fst : Domain → T) h) (rim_inj (congrArg Prod.snd h))

abbrev window := closedBall (0:Plane) (1/4)
def liftAt (z u : Plane) := (modOne (z.1+u.1),modOne (z.2+u.2))

theorem window_inj (z) : InjOn (liftAt z) window := by
  have m {a : ℝ} (l : ‖a‖ ≤ 1/4) : a ∈ Ico (-(1/2):ℝ) (-(1/2)+1) := by
    rw [neg_add_eq_sub,sub_half]
    exact Ioo_subset_Ico_self (abs_lt.mp ((Real.norm_eq_abs a ▸ l).trans_lt
      (by norm_num : (1:ℝ)/4 < 1/2)))
  have inj {a b c : ℝ} (u : ‖a‖ ≤ 1/4) (v : ‖b‖ ≤ 1/4) (e : modOne (c+a) = modOne (c+b)) :
      a = b := by
    rw [modOne_add,modOne_add] at e
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (m u) (m v)).mp (add_left_cancel e)
  intro u i v j e
  have a : ‖u‖ ≤ 1/4 := by simpa using i
  have b : ‖v‖ ≤ 1/4 := by simpa using j
  exact Prod.ext
    (inj ((norm_fst_le _).trans a) ((norm_fst_le _).trans b) (Prod.mk.inj e).1)
    (inj ((norm_snd_le _).trans a) ((norm_snd_le _).trans b) (Prod.mk.inj e).2)

theorem Lining.chart (p : Lining F) (i : x ∈ F '' skin) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane (F '' skin) E x := by
  rw [← angles_range] at i ⊢
  obtain ⟨⟨s,t⟩,rfl⟩ := i
  obtain ⟨a,rfl⟩ := (show Surjective modOne from QuotientAddGroup.mk_surjective) s
  obtain ⟨b,rfl⟩ := (show Surjective modOne from QuotientAddGroup.mk_surjective) t
  let z := (a,b)
  have op : IsOpenMap modOne := (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap
  have o : IsOpenMap (liftAt z) := (op.prodMap op).comp (Homeomorph.addLeft z).isOpenMap
  have h : Continuous (liftAt z) := (modOne_cont.prodMap modOne_cont).comp (Homeomorph.addLeft z).continuous
  have n : window ∈ 𝓝 0 := closedBall_mem_nhds _ (by norm_num)
  have e : liftAt z 0 = (modOne a,modOne b) := by simp [liftAt,z]
  have m := Writes.ident window id
  have c := p.param
  refine flat_patch (D:=window) (d:=angles F ∘ liftAt z)
    (p.pl.angle ((Writes.const _ id a).add m.fst) ((Writes.const _ id b).add m.snd)
      (isCompact_closedBall _ _))
    (c.continuous.comp h).continuousOn
    (c.injective.injOn.comp (window_inj z) (mapsTo_univ _ _))
    (isCompact_closedBall _ _) n (image_subset_iff.mpr fun _ _ => mem_range_self _) ?_
    (congrArg _ e)
  rw [image_comp,← e]
  exact c.toIsInducing.image_mem_nhdsWithin (o.image_mem_nhds n)

theorem Lining.flat (p : Lining F) : Sides.Flat (F '' skin) Plane := by
  intro x m
  obtain ⟨E,_,_,h⟩ := p.chart m
  exact ⟨E,h⟩

end
end Tame.Subdivision

end
