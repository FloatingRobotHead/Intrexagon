module

public import Intrexagon.Generic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {f : X → Y} {A D : Set X} {C : Set Y}

structure MinimalCover (f : X → Y) (D : Set X) (C : Set Y) : Prop where
  compact : IsCompact D
  cont : ContinuousOn f D
  onto : f '' D = C
  least : ∀ E ⊆ D, IsCompact E → C ⊆ f '' E → D ⊆ E

theorem minimal_cover (k : IsCompact A) (c : ContinuousOn f A)
    (j : IsCompact C) (cover : C ⊆ f '' A) : ∃ D ⊆ A, MinimalCover f D C := by
  let S := {B | B ⊆ A ∧ IsCompact B ∧ f '' B = C}
  let B := A ∩ f ⁻¹' C
  have base : B ∈ S := by
    refine ⟨inter_subset_left,k.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed k.isClosed j.isClosed) inter_subset_left,?_⟩
    apply Subset.antisymm
    · rintro _ ⟨x,m,rfl⟩
      exact m.2
    intro y hy
    obtain ⟨x,m,rfl⟩ := cover hy
    exact ⟨x,⟨m,hy⟩,rfl⟩
  have step (s : Set (Set X)) (hs : s ⊆ S) (ch : IsChain (· ⊆ ·) s) (ne : s.Nonempty) :
      ∃ B ∈ S, ∀ t ∈ s, B ⊆ t := by
    obtain ⟨b,m⟩ := ne
    have sb := sInter_subset_of_mem m
    have sub : ⋂₀ s ⊆ A := sb.trans (hs m).1
    have cl : IsClosed (⋂₀ s) := isClosed_sInter fun _ n => (hs n).2.1.isClosed
    refine ⟨_,⟨sub,k.of_isClosed_subset cl sub,?_⟩,fun _ t => sInter_subset_of_mem t⟩
    refine Subset.antisymm ((image_mono sb).trans (hs m).2.2.subset) ?_
    intro y hy
    let W (i : s) := i.val ∩ f ⁻¹' {y}
    have dir : Directed (· ⊇ ·) W := by
      intro i j
      rcases ch.total i.property j.property with l|l
      · exact ⟨i,Subset.rfl,inter_subset_inter_left _ l⟩
      exact ⟨j,inter_subset_inter_left _ l,Subset.rfl⟩
    have full (i : s) : (W i).Nonempty := by
      obtain ⟨x,a,rfl⟩ := (hs i.property).2.2.symm.subset hy
      exact ⟨x,a,rfl⟩
    have clo (i : s) : IsClosed (W i) :=
      (c.mono (hs i.property).1).preimage_isClosed_of_isClosed
        (hs i.property).2.1.isClosed isClosed_singleton
    have cp (i : s) : IsCompact (W i) :=
      (hs i.property).2.1.of_isClosed_subset (clo i) inter_subset_left
    have : Nonempty s := ⟨⟨b,m⟩⟩
    obtain ⟨x,w⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      W dir full cp clo
    exact ⟨x,mem_sInter.mpr fun _ h => (mem_iInter.mp w ⟨_,h⟩).1,(mem_iInter.mp w ⟨b,m⟩).2⟩
  obtain ⟨D,_,h⟩ := zorn_superset_nonempty S step B base
  obtain ⟨v,a,e⟩ := h.1
  refine ⟨D,v,a,c.mono v,e,?_⟩
  intro E s k d
  exact h.2 ⟨s.trans v,k,Subset.antisymm ((image_mono s).trans e.subset) d⟩ s

variable (h : MinimalCover f D C)

def MinimalCover.map (h : MinimalCover f D C) (x : D) : C :=
  ⟨f x,h.onto.subset (mem_image_of_mem _ x.property)⟩

omit [T2Space X] [T2Space Y] in
theorem MinimalCover.continuous : Continuous h.map :=
  h.cont.domRestrict.subtype_mk _

omit [T2Space X] [T2Space Y] in
theorem MinimalCover.surj : Function.Surjective h.map := by
  intro y
  obtain ⟨x,m,e⟩ := h.onto.symm.subset y.property
  exact ⟨⟨x,m⟩,Subtype.ext e⟩

omit [T2Space X] in
theorem MinimalCover.closed : IsClosedMap h.map := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp h.compact
  exact h.continuous.isClosedMap

omit [T2Space X] [T2Space Y] in
theorem MinimalCover.fiber_inside {U : Set D} (o : IsOpen U) (n : U.Nonempty) :
    ∃ y : C, ∀ x, h.map x = y → x ∈ U := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp h.compact
  by_contra! k
  let E := Subtype.val '' Uᶜ
  have sub : E ⊆ D := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have v := h.least E sub (o.isClosed_compl.isCompact.image continuous_subtype_val) (by
    intro y my
    obtain ⟨x,e,z⟩ := k ⟨y,my⟩
    exact ⟨x,mem_image_of_mem _ z,congrArg Subtype.val e⟩)
  obtain ⟨x,m⟩ := n
  obtain ⟨z,b,e⟩ := v x.property
  exact b ((Subtype.ext e : z = x).symm ▸ m)

theorem MinimalCover.open_part {U : Set D} (o : IsOpen U) (n : U.Nonempty) :
    ∃ V : Set C, IsOpen V ∧ V.Nonempty ∧ V ⊆ h.map '' U := by
  obtain ⟨y,p⟩ := h.fiber_inside o n
  refine ⟨(h.map '' Uᶜ)ᶜ,(h.closed _ o.isClosed_compl).isOpen_compl,⟨y,?_⟩,?_⟩
  · rintro ⟨x,u,e⟩
    exact u (p x e)
  intro v m
  obtain ⟨x,rfl⟩ := h.surj v
  exact mem_image_of_mem _ (by_contra fun a => m (mem_image_of_mem _ a))

theorem MinimalCover.nowhere {E : Set D} (k : IsNowhereDense E) :
    IsNowhereDense (h.map '' E) := by
  have a := h.closed (closure E) isClosed_closure
  have sub := closure_minimal (image_mono (subset_closure (s := E))) a
  rw [IsNowhereDense,Set.eq_empty_iff_forall_notMem]
  intro y m
  let V := interior (closure (h.map '' E))
  have op : IsOpen (h.map ⁻¹' V) := isOpen_interior.preimage h.continuous
  obtain ⟨x,rfl⟩ := h.surj y
  have n : (h.map ⁻¹' V \ closure E).Nonempty := by
    by_contra none
    have p : h.map ⁻¹' V ⊆ closure E := fun x mx => by_contra fun t => none ⟨x,mx,t⟩
    exact (show x ∈ interior (closure E) from interior_maximal p op m) |>
      fun t => notMem_empty _ (k ▸ t)
  obtain ⟨y,w⟩ := h.fiber_inside (op.sdiff isClosed_closure) n
  obtain ⟨x,e⟩ := h.surj y
  have my : y ∈ V := e ▸ (show h.map x ∈ V from (w _ e).1)
  obtain ⟨i,z,g⟩ := sub (interior_subset my)
  exact (w i g).2 z

theorem MinimalCover.meagre {E : Set D} (m : IsMeagre E) : IsMeagre (h.map '' E) := by
  obtain ⟨S,y,c,s⟩ := isMeagre_iff_countable_union_isNowhereDense.mp m
  refine (isMeagre_biUnion c (f := fun t => h.map '' t)
    (fun t mt => (h.nowhere (y t mt)).isMeagre)).mono ?_
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨t,a,b⟩ := mem_sUnion.mp (s m)
  exact mem_iUnion₂.mpr ⟨t,a,mem_image_of_mem _ b⟩

theorem MinimalCover.transfer {P : D → Prop} (p : ∀ᶠ x in residual D, P x) :
    ∀ᶠ y in residual C, ∀ x, h.map x = y → P x := by
  have k : IsMeagre {x | ¬ P x} := by
    unfold IsMeagre
    filter_upwards [p] with x v using not_not.mpr v
  filter_upwards [show (h.map '' {x | ¬ P x})ᶜ ∈ residual C from h.meagre k]
    with y m x e using by_contra fun n => m ⟨x,n,e⟩

theorem compact_viewers (k : IsCompact A) (c : ContinuousOn f A)
    (j : IsCompact C) (cover : C ⊆ f '' A) :
    ∃ D ⊆ A, ∃ h : MinimalCover f D C, ∀ E : Set D, IsMeagre E → IsMeagre (h.map '' E) := by
  obtain ⟨D,s,h⟩ := minimal_cover k c j cover
  exact ⟨D,s,h,fun _ => h.meagre⟩

end
end Tame.Angle

end
