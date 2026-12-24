module

public import Intrexagon.TurnPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turn
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {F : Domain → X}
    {D : Set X}

theorem decode (cf : Continuous F) (hi : InjOn F Tube) :
    ∃ J : X → Domain, ContinuousOn J (F '' Tube) ∧ (∀ x, J x ∈ Tube) ∧
      (∀ p ∈ Tube, J (F p) = p) ∧ (∀ x ∈ F '' Tube, F (J x) = x) := by
  let : CompactSpace Tube := isCompact_iff_compactSpace.mp compact_tube
  let : Nonempty Tube := ⟨⟨(0,0),by simp [Tube]⟩⟩
  let G : Tube → X := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := cf.comp continuous_subtype_val
  have emb := cg.isClosedEmbedding inj
  let j := invFun G
  have back (x) (hx : x ∈ F '' Tube) : G (j x) = x := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact congrArg G (leftInverse_invFun inj (⟨p,hp⟩ : Tube))
  have cj : ContinuousOn j (F '' Tube) := by
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact continuous_id.continuousOn.congr back
  exact ⟨fun x => (j x).val,continuous_subtype_val.comp_continuousOn cj,
    fun x => (j x).property,fun p hp =>
      congrArg Subtype.val (leftInverse_invFun inj (⟨p,hp⟩ : Tube)),back⟩

theorem push (cf : Continuous F) (hi : InjOn F Tube) (ho : IsOpen (F '' OpenTube))
    (cD : IsClosed D) {f : I → Strip} (cp : Continuous f)
    (one : (f 1).1 = (f 0).1 + 1) (same : (f 1).2 = (f 0).2)
    (inside : ∀ t, ‖(f t).2‖ < 1)
    (avoid : ∀ t, F (wrap (f t)) ∉ D) :
    ∃ (R : X → X) (g : Domain → Z), ContinuousOn R D ∧
      (∀ x ∈ D, R x ∈ exterior F) ∧
      (∀ x ∈ D, x ∈ exterior F → R x = x) ∧
      ContinuousOn g (Tube ∩ F ⁻¹' D) ∧
      ∀ p ∈ Tube, F p ∈ D → ‖g p‖ = 1 ∧ R (F p) = F (p.1,g p) := by
  classical
  let S := Tube ∩ F ⁻¹' D
  have cS : IsClosed S := compact_tube.isClosed.inter (cD.preimage cf)
  have safe_f (t : I) : f t ∈ safe S := ⟨inside t,fun m => avoid t m.2⟩
  obtain ⟨g,cg,ng,eg⟩ := to_rim cS inter_subset_left cp safe_f one same
  obtain ⟨j,cj,mj,e,b⟩ := decode cf hi
  let R (x : X) := if x ∈ F '' Tube then F ((j x).1,g (j x)) else x
  have act (p) (hp : p ∈ Tube) (hd : F p ∈ D) :
      ‖g p‖ = 1 ∧ R (F p) = F (p.1,g p) := by
    refine ⟨ng p ⟨hp,hd⟩,?_⟩
    simp only [R,ite_eq_left (mem_image_of_mem F hp),e p hp]
  have fix (x) (hx : x ∈ D) (out : x ∈ exterior F) : R x = x := by
    by_cases u : x ∈ F '' Tube
    · obtain ⟨p,hp,rfl⟩ := u
      have unit : ‖p.2‖ = 1 := le_antisymm hp (le_of_not_gt fun h => out ⟨p,h,rfl⟩)
      rw [(act p hp hx).2,eg p ⟨hp,hx⟩ unit]
    exact ite_eq_right u
  have cover : D = D ∩ (F '' Tube) ∪ D ∩ exterior F := by
    ext x
    constructor
    · intro hx
      by_cases o : x ∈ F '' OpenTube
      · obtain ⟨p,hp,rfl⟩ := o
        exact Or.inl ⟨hx,p,(show ‖p.2‖ < 1 from hp).le,rfl⟩
      exact Or.inr ⟨hx,o⟩
    rintro (h|h) <;> exact h.1
  refine ⟨R,g,?_,?_,fix,cg,act⟩
  · have sub : MapsTo j (D ∩ (F '' Tube)) S := by
      intro x hx
      exact ⟨mj x,show F (j x) ∈ D from (b x hx.2).symm ▸ hx.1⟩
    have c := cj.mono (show D ∩ (F '' Tube) ⊆ F '' Tube from inter_subset_right)
    rw [cover]
    apply ContinuousOn.union_of_isClosed _ _ (cD.inter (compact_tube.image cf).isClosed)
      (cD.inter ho.isClosed_compl)
    · exact (cf.comp_continuousOn (c.fst.prodMk (cg.comp c sub))).congr
        (fun x hx => ite_eq_left hx.2)
    · exact continuous_id.continuousOn.congr (fun x hx => fix x hx.1 hx.2)
  · intro x hx
    by_cases u : x ∈ F '' Tube
    · obtain ⟨p,hp,rfl⟩ := u
      rw [(act p hp hx).2]
      exact mem_exterior hi (p := (p.1,g p)) (act p hp hx).1
    have o : x ∈ exterior F := by
      rintro ⟨p,hp,rfl⟩
      exact u ⟨p,(show ‖p.2‖ < 1 from hp).le,rfl⟩
    rwa [fix x hx o]

end
end Tame.Turn

end
