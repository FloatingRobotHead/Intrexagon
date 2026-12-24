module

public import Tame.KnotRay
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Knot
open Set Topology
noncomputable section

variable (K : Knot) {P : Set Space} {t : ℝ}

theorem connected_turn {C : Set Space} {a : ℝ} (closed : IsClosed C) (conn : IsPreconnected C)
    (sub : C ⊆ range K.curve) (off : K.curve a ∉ C) :
    IsPreconnected (Icc a (a+1) ∩ K.curve ⁻¹' C) := by
  let D := Icc a (a+1) ∩ K.curve ⁻¹' C
  have emb := Ray.turn_embedding K (closed.preimage K.continuous) (a := a) off
  have im : range (fun x : D => K.curve x) = C :=
    (range_domRestrict K.curve D).trans (Ray.turn_image K sub a)
  have pc : IsPreconnected (univ : Set D) := by
    rw [← emb.isInducing.isPreconnected_image, image_univ, im]
    exact conn
  have h := pc.image Subtype.val continuous_subtype_val.continuousOn
  rwa [image_univ,Subtype.range_val] at h

theorem section_lift (hP : IsClosed P) (ht : K.curve t ∈ P) :
    connectedComponentIn (range K.curve ∩ P) (K.curve t) =
      K.curve '' connectedComponentIn (K.curve ⁻¹' P) t := by
  let C := connectedComponentIn (range K.curve ∩ P) (K.curve t)
  have sub : C ⊆ range K.curve ∩ P := connectedComponentIn_subset _ _
  have ht' : K.curve t ∈ range K.curve ∩ P := ⟨mem_range_self _,ht⟩
  apply Subset.antisymm
  case h₂ =>
    apply (K.continuous.image_connectedComponentIn_subset
      (show t ∈ K.curve ⁻¹' P from ht)).trans
    exact connectedComponentIn_mono _ (subset_inter (image_subset_range _ _)
      (image_preimage_subset _ _))
  by_cases all : ∀ s, K.curve s ∈ P
  · intro y hy
    obtain ⟨s,rfl⟩ := (sub hy).1
    exact ⟨s,isPreconnected_univ.subset_connectedComponentIn (mem_univ t)
      (fun x _ => all x) (mem_univ s),rfl⟩
  obtain ⟨r,hr⟩ := not_forall.mp all
  obtain ⟨a,⟨l,u⟩,e⟩ := K.periodic.exists_mem_Ioc zero_lt_one r (t-1)
  have off : K.curve a ∉ C := fun h => hr (e.symm ▸ (sub h).2)
  have bt : t ∈ Icc a (a+1) := ⟨by rwa [sub_add_cancel] at u,(sub_lt_iff_lt_add.mp l).le⟩
  let D := Icc a (a+1) ∩ (K.curve ⁻¹' C)
  have closed : IsClosed C := by
    unfold C
    rw [connectedComponentIn_eq_image ht']
    exact ((Ray.knot_compact K).isClosed.inter hP).isClosedMap_subtype_val _
      isClosed_connectedComponent
  have subK : C ⊆ range K.curve := fun _ h => (sub h).1
  have conn := K.connected_turn closed isPreconnected_connectedComponentIn subK off
  have inside : D ⊆ K.curve ⁻¹' P := fun _ h => (sub h.2).2
  have td : t ∈ D := ⟨bt,mem_connectedComponentIn ht'⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := show y ∈ K.curve '' D from (Ray.turn_image K subK a).symm ▸ hy
  exact ⟨u,conn.subset_connectedComponentIn td inside hu,rfl⟩

theorem section_interval (hP : IsClosed P) (ht : K.curve t ∈ P) {y : Space}
    (hy : y ∈ connectedComponentIn (range K.curve ∩ P) (K.curve t)) :
    ∃ s, K.curve s = y ∧ ∀ u ∈ uIcc t s, K.curve u ∈ P := by
  rw [K.section_lift hP ht] at hy
  obtain ⟨s,hs,rfl⟩ := hy
  have sub := isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
    (mem_connectedComponentIn (show t ∈ K.curve ⁻¹' P from ht)) hs
  exact ⟨s,rfl,fun _ hu => connectedComponentIn_subset (K.curve ⁻¹' P) t (sub hu)⟩

end
end Tame.Knot

end
