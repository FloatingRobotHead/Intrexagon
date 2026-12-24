module

public import Intrexagon.PolyDisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S U : Set X}

theorem fills (s : IsPreconnected S) (m : (S ∩ U).Nonempty)
    (k : closure U ∩ S ⊆ U) (v : ∀ x ∈ S ∩ U, U ∈ 𝓝[S] x) : S ⊆ U := by
  have := isPreconnected_iff_preconnectedSpace.mp s
  let B := (Subtype.val : S → X) ⁻¹' U
  have e : B = Subtype.val ⁻¹' closure U := by
    ext x
    exact ⟨fun h => subset_closure h,fun h => k ⟨h,x.property⟩⟩
  have p : IsClopen B := by
    refine ⟨by rw [e]; exact isClosed_closure.preimage continuous_subtype_val,isOpen_iff_mem_nhds.mpr ?_⟩
    intro x h
    have t : Tendsto (@Subtype.val X (· ∈ S)) (𝓝 x) (𝓝[S] x.val) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall fun z => z.property)
    exact t (v _ ⟨x.property,h⟩)
  obtain ⟨x,a,b⟩ := m
  intro y j
  have r : (⟨y,j⟩ : S) ∈ B := by rw [p.eq_univ ⟨⟨x,a⟩,b⟩]; exact mem_univ _
  exact r

theorem inverse_cont [T2Space Y] {f : X → Y} {g : Y → X}
    (k : IsCompact S) (c : ContinuousOn f S) (i : InjOn f S)
    (l : LeftInvOn g f S) : ContinuousOn g (f '' S) := by
  have := isCompact_iff_compactSpace.mp k
  let t := S.domRestrict f
  have e : IsEmbedding t := ((continuousOn_iff_continuous_domRestrict.mp c).isClosedEmbedding
    (fun x y h => Subtype.ext (i x.property y.property h))).isEmbedding
  rw [show f '' S = t '' univ by rw [image_univ]; exact (range_domRestrict _ _).symm]
  apply e.isInducing.continuousOn_image_iff.mpr
  rw [show g ∘ t = Subtype.val from funext fun x => l x.property]
  exact continuous_subtype_val.continuousOn

def Surface (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ (f : X → Plane) (U : Set X), U ∈ 𝓝[S] x ∧ ContinuousOn f U ∧ InjOn f U

theorem Surface.opens (s : Surface S) {D : Set Plane} {d : Plane → X}
    (c : ContinuousOn d D) (i : InjOn d D) (m : MapsTo d D S) {z : Plane} (h : D ∈ 𝓝 z) :
    d '' D ∈ 𝓝[S] d z := by
  have a := mem_of_mem_nhds h
  obtain ⟨f,U,t,p,r⟩ := s (d z) (m a)
  have q : Tendsto d (𝓝 z) (𝓝[S] d z) := by
    have l := (c z a).tendsto_nhdsWithin m
    rwa [nhdsWithin_eq_nhds.mpr h] at l
  let B := D ∩ d ⁻¹' U
  have k : B ∈ 𝓝 z := inter_mem h (q t)
  have w : MapsTo d B U := fun _ u => u.2
  have y := plane_interior k (p.comp (c.mono inter_subset_left) w)
    (r.comp (i.mono inter_subset_left) w)
  have o : Tendsto f (𝓝[S] d z) (𝓝 (f (d z))) :=
    (p _ (w (mem_of_mem_nhds k))).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr t))
  filter_upwards [o y,t] with x j b
  obtain ⟨v,u,e⟩ := j
  exact ⟨v,u.1,r (w u) b e⟩

theorem Surface.transport {f : Y → X} (s : Surface S) {T : Set Y} (c : ContinuousOn f T)
    (i : InjOn f T) (m : MapsTo f T S) : Surface T := by
  intro y a
  obtain ⟨g,D,h,p,j⟩ := s _ (m a)
  have l : MapsTo f (T ∩ f ⁻¹' D) D := fun _ r => r.2
  exact ⟨g ∘ f,_,inter_mem self_mem_nhdsWithin (((c y a).tendsto_nhdsWithin m) h),
    p.comp (c.mono inter_subset_left) l,j.comp (i.mono inter_subset_left) l⟩

theorem cube_surface : Surface cube := by
  intro p _
  let e := straighten p
  let U := {x | (e x).1 = 0}
  have u : U ∈ 𝓝[cube] p := by
    filter_upwards [self_mem_nhdsWithin,(straighten_at p).filter_mono nhdsWithin_le_nhds] with x h m
    exact m.mp h
  refine ⟨fun x => (e x).2,U,u,e.continuous.snd.continuousOn,?_⟩
  exact fun _ h _ k a => e.injective (Prod.ext (Eq.trans h (Eq.symm k)) a)

variable {S : Set R3} {d : Plane → R3}

theorem Surface.disk (s : Surface S) (p : Disk d) (m : d '' slab ⊆ S)
    (x : R3) (a : x ∈ d '' inner) : d '' inner ∈ 𝓝[S] x := by
  obtain ⟨z,b,rfl⟩ := a
  exact s.opens (p.cont.mono inner_slab) (p.inj.mono inner_slab)
    (fun y l => m ⟨y,inner_slab l,rfl⟩) (isOpen_ball.mem_nhds b)

theorem Disk.whole (p : Disk d) (s : Surface S) (m : d '' slab ⊆ S)
    {D : Set R3} (c : IsPreconnected D) (a : D ⊆ S)
    (b : Disjoint D (range (d ∘ rim))) (j : (D ∩ d '' inner).Nonempty) : D ⊆ d '' inner := by
  refine fills c j ?_ fun x h => mem_of_superset
    (show d '' inner ∈ 𝓝[D] x from (nhdsWithin_mono x a) (s.disk p m x h.2)) Subset.rfl
  rw [p.full,Disk.split]
  rintro x ⟨h,u⟩
  exact h.resolve_right (disjoint_left.mp b u)

theorem Disk.connected (p : Disk d) : IsPreconnected (d '' inner) :=
  (convex_ball _ _).isPreconnected.image _ (p.cont.mono inner_slab)

end
end Tame.Poly

end
