module

public import Intrexagon.AngularReframe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a c i j k x y z u v r s L : ℝ} {D E F : Set ℝ} {A : Pt}
  {C H : Set Pt}
open Turn

variable {J' : Camera}

theorem Viewing.reframe (v : Viewing J K t D C) (f : Faithful J')
    (n : ∀ i ∈ D, depth J' K t i < 0) :
    ∃ H, Viewing J' K t D H ∧ (Native J K t C → Native J' K t H) := by
  let e := basis v.faithful
  let F := e.change J'
  let G := (basis f).change J
  let H := F '' C
  have id₁ (i) (m : i ∈ D) : F (proj J K t i) = proj J' K t i := e.change_at J' (v.neg i m).ne
  have id₂ (i) (m : i ∈ D) : G (proj J' K t i) = proj J K t i :=
    (basis f).change_at J (n i m).ne
  have rev (A) (m : A ∈ C) : G (F A) = A := by
    obtain ⟨i,u,rfl⟩ := v.cover.onto.symm.subset m
    rw [id₁ i u,id₂ i u]
  have eq : proj J' K t '' D = H := by
    unfold H
    rw [← v.cover.onto,image_image]
    exact image_congr (fun i m => (id₁ i m).symm)
  have z : ∀ x ∈ C, J'.L (e.lift x) ≠ 0 := by
    intro x m
    obtain ⟨i,u,rfl⟩ := v.cover.onto.symm.subset m
    change J'.L (e.lift (coords J (ray K t i))) ≠ 0
    rw [e.normalize (v.neg i u).ne,map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (v.neg i u).ne) (n i u).ne
  have c : ContinuousOn F C := e.change_ct z
  have k := v.compact.image_of_continuousOn c
  have minimal : MinimalCover (proj J' K t) D H := by
    refine ⟨v.cover.compact,fun _ m => (angle_ct (n _ m).ne).continuousWithinAt,eq,?_⟩
    intro E s j a
    apply v.cover.least E s j
    intro x m
    obtain ⟨i,u,g⟩ := a (mem_image_of_mem _ m)
    exact ⟨i,u,by rw [← id₂ i (s u),g,rev x m]⟩
  refine ⟨H,⟨f,v.live,n,v.nonempty.image _,k,e.rich v.rich z,minimal⟩,?_⟩
  intro r
  have hf : BijOn F C H :=
    ⟨mapsTo_image _ _,fun x m y u a => by rw [← rev x m,← rev y u,a],Subset.rfl⟩
  let σ : C ≃ H := Equiv.ofBijective (fun x => ⟨F x,mem_image_of_mem _ x.property⟩)
    ⟨fun x y k => Subtype.ext (hf.injOn x.property y.property (congrArg Subtype.val k)),
      by rintro ⟨_,x,m,rfl⟩; exact ⟨⟨x,m⟩,rfl⟩⟩
  let _ := isCompact_iff_compactSpace.mp v.compact
  have u : Continuous σ := c.domRestrict.subtype_mk _
  let σ' : C ≃ₜ H := u.homeoOfEquivCompactToT2
  unfold Native
  rw [← σ'.residual_map_eq, eventually_map]
  unfold Native at r
  filter_upwards [r] with x a
  change Approach J' K t (F x)
  obtain ⟨i,m,e⟩ := v.cover.onto.symm.subset x.property
  rw [← e,id₁ i m]
  rw [← e] at a
  exact a.change v.faithful (v.neg _ m) (n i m)

end
end Tame.Angle

end
