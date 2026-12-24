module

public import Intrexagon.GlideOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L R : ℝ} {D F V : Set ℝ}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip} {S T' : Set ℝ}

def AllowsMotion (J : Camera) (K : Knot) (t p : ℝ) (V : Set ℝ) :=
  ∀ {L R : ℝ}, UpperArc J K p L t R → Icc L R ⊆ V →
    ∀ S T' : Set ℝ, IsCompact S → IsCompact T' → S ∪ T' = Icc L R → t ∈ T' →
      (∀ i ∈ S, i ∈ T' → i = t) → (∀ i ∈ S, ¬ Force J K p t i) →
      ∃ M, PreparedView (Chord.image J K p) L t R S M

theorem UpperArc.bond (h : UpperArc J K p L t R) (mi : i ∈ Icc L R)
    (ne : i ≠ t) (e : proj J K p i = proj J K p t) :
    Bond J K p t i :=
  ⟨h.live _ ⟨h.lt.le,h.tr.le⟩,h.live _ mi,e.symm,h.above i mi ne e⟩

theorem Scene.allows (s : Scene J K t D C p) : ∃ V ∈ 𝓝 t, AllowsMotion J K t p V := by
  by_cases w : ∃ᶠ i in 𝓝 t, Bond J K p t i ∧ ¬ OrdinaryFull J K p t i
  · obtain ⟨F,h,k,V,low,on⟩ := s.weak_axis w.exists
    have cf : ∃ᶠ i in 𝓝 t, WeakReturn J K t p i C :=
      (w.and_eventually (eventually_mem_set.mpr low)).mono fun i e =>
        ⟨e.1.1,e.1.2,(on i e.2 e.1.1).2 e.1.2⟩
    refine ⟨V,low,?_⟩
    intro L R d inc S T' cs ct u m q y
    have sub : S ⊆ Icc L R := u ▸ subset_union_left
    refine PreparedView.of_route (v:=F.axis) (T':=T')
      ⟨isCompact_Icc,cs,ct,u,m,q,d.track.cont,?_,d.track.inj,
       fun _ mi => d.above _ (sub mi),?_⟩ (d.core.split.thin d.short d.live)
    · intro i mi
      have z := (d.live i mi).near tendsto_const_nhds tendsto_id
      exact z.2.1.prodMk_nhds z.2.2
    intro i mi l e j mj f
    have b : Bond J K p t i :=
      ⟨d.live _ ⟨d.lt.le,d.tr.le⟩,d.live _ (sub mi),e.symm,l⟩
    apply s.safe h k cf b ((on _ (inc (sub mi)) b).2 (fun x => y _ mi ⟨b,x⟩))
    by_cases z : j = t
    · exact Or.inl z
    have w := d.bond mj z f
    exact Or.inr ⟨w,(on _ (inc mj) w).1⟩
  refine ⟨_,not_frequently.mp w,?_⟩
  intro L R d inc S T' cs ct u m q y
  refine ⟨_,PreparedView.refl (d.core.split.thin d.short d.live) ?_⟩
  intro i mi e
  by_contra ne
  have a : i ∈ Icc L R := u ▸ Or.inl mi
  have b := d.bond a ne e
  exact inc a ⟨b,fun x => y _ mi ⟨b,x⟩⟩

end
end Tame.Angle

end
