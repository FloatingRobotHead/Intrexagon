module

public import Intrexagon.BankSign
public import Intrexagon.SleeveSmall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ} {I O : Set Sphere}
  {M : Set R3} {d e f g : Plane → R3}

abbrev onK (K : Knot) (t : ℝ) : Sphere := ↑(K.curve t)
abbrev surface (S : Set Space) : Set Sphere := OnePoint.some '' S
def place (H : Space ≃ₜ R3) (x : R3) : Sphere := ↑(H.symm x)
theorem place_open (H : Space ≃ₜ R3) : IsOpenEmbedding (place H) :=
  OnePoint.isOpenEmbedding_coe.comp H.symm.isOpenEmbedding
theorem place_inj (H : Space ≃ₜ R3) : Injective (place H) := (place_open H).injective

@[simp] theorem place_apply (H : Space ≃ₜ R3) (x : Space) : place H (H x) = (↑x : Sphere) := by
  simp only [place,Homeomorph.symm_apply_apply]

theorem place_image (H : Space ≃ₜ R3) (S : Set Space) : place H '' (H '' S) = surface S := by
  rw [image_image]
  exact image_congr fun _ _ => place_apply _ _

theorem place_preimage (H : Space ≃ₜ R3) (S : Set Space) : place H ⁻¹' surface S = H '' S := by
  rw [← place_image H,(place_inj H).preimage_image]

theorem place_round (h : Poly.Round M) (H : Space ≃ₜ R3) : Standard (place H '' M) := by
  rw [show place H '' M = H.symm.onePointCongr '' (OnePoint.some '' M)
    from image_comp H.symm.onePointCongr OnePoint.some M]
  exact (standard_round h).map _

theorem surface_standard (s : Links K H S a b) : Standard (surface S) :=
  place_image H S ▸ place_round s.round H

theorem onK_cont (K : Knot) : Continuous (onK K) := OnePoint.continuous_coe.comp K.continuous
theorem period (K : Knot) (a : ℝ) : onK K (a+1) = onK K a := congrArg OnePoint.some (K.periodic a)

structure Cell (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (I O : Set Sphere) (a b : ℝ) : Prop where
  made : PL.Made H
  links : Links K H S a b
  lt : a < b
  short : b < a+1
  split : Split (surface S) I O
  arc : MapsTo (onK K) (Ioo a b) I
  rest : MapsTo (onK K) (Ioo b (a+1)) O

theorem distinct_sides (s : Links K H S a b) (q : Split (surface S) I O)
    (i : a < t) (j : t < b) (k : b < u) (l : u < a+1) (m : onK K t ∈ I) :
    onK K u ∈ O := by
  have n := Links.avoid s (j.trans k |> i.trans) l k.ne' (i.trans j) (k.trans l)
  refine (q.out (mt OnePoint.coe_injective.mem_set_image.mp n)).resolve_left fun h => ?_
  obtain ⟨f,g,w,_⟩ := q.sign
  have sign : ∀ z, Sides.Signed (H '' S) (f ∘ place H) z := by
    rw [← place_preimage H S]
    exact Banks.open_sign (place_open H) g
  apply Links.ordered s i j k l sign
  simp only [comp_apply,place_apply]
  exact (w _ m).trans (w _ h).symm

theorem cell (h : PL.Made H) (s : Links K H S a b) (i : a < b) (j : b < a+1) :
    ∃ I O, Cell K H S I O a b := by
  obtain ⟨t,l,r⟩ := exists_between i
  have d : Disjoint (onK K '' Ioo a b) (surface S) := by
    rw [disjoint_left]
    rintro _ ⟨z,⟨u,v⟩,rfl⟩
    exact mt OnePoint.coe_injective.mem_set_image.mp (Links.avoid s u (v.trans j) v.ne i j)
  obtain ⟨I,O,q,m⟩ := (surface_standard s).at_point
    (disjoint_left.mp d (show onK K t ∈ onK K '' Ioo a b from ⟨t,⟨l,r⟩,rfl⟩))
  refine ⟨_,_,h,s,i,j,q,image_subset_iff.mp
    (q.fills (isPreconnected_Ioo.image _ (onK_cont K).continuousOn) d ⟨_,⟨t,⟨l,r⟩,rfl⟩,m⟩),?_⟩
  exact fun _ y => distinct_sides s q l r y.1 y.2 m

namespace Cell
variable (s : Cell K H S I O a b)
include s

theorem closed_arc : MapsTo (onK K) (Icc a b) (closure I) := by
  intro t m
  refine closure_mono s.arc.image_subset (mem_closure_image (onK_cont K).continuousAt ?_)
  rwa [closure_Ioo s.lt.ne]

theorem first : onK K a ∈ surface S := mem_image_of_mem _ (Links.first s.links)
theorem last : onK K b ∈ surface S := mem_image_of_mem _ (Links.last s.links)
theorem standard : Standard (surface S) := surface_standard s.links

theorem closed_rest : MapsTo (onK K) (Icc b (a+1)) (closure O) := by
  intro t m
  refine closure_mono s.rest.image_subset (mem_closure_image (onK_cont K).continuousAt ?_)
  rwa [closure_Ioo s.short.ne]

theorem sector : Sector K H S (OnePoint.some ⁻¹' closure O) a b := by
  refine ⟨s.made,s.links,s.lt,s.short,isClosed_closure.preimage OnePoint.continuous_coe,
    fun _ h => s.split.right.limit (mem_image_of_mem _ h),?_,?_,s.closed_rest⟩
  · intro z i j
    have t := (s.split.right.edge.subset i).resolve_right (mt OnePoint.coe_injective.mem_set_image.mp j)
    exact (OnePoint.continuous_coe.tendsto z) (mem_of_superset (s.split.right.opened.mem_nhds t)
      subset_closure)
  exact fun _ h e => s.split.swap.opposite.subset e (s.arc h)

theorem rechart (j : PL.Made J) (q : EqOn J H S) : Cell K J S I O a b :=
  ⟨j,Links.agree s.links q,s.lt,s.short,s.split,s.arc,s.rest⟩

end Cell

end
end Tame.Subdivision

end
