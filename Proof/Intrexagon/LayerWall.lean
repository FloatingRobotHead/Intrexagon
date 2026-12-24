module

public import Intrexagon.LayerSquare

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F G : Domain → R3} {x : R3}
  {u v z : Plane} {s t : T} {a b r : ℝ}
variable {m : ℤ} {J : Domain → Sphere} {k l : ℝ}

abbrev windowT := (univ : Set T) ×ˢ spanI
def sweepTube (p : (T × ℝ) × ℝ) : Domain := (p.1.1,leaf p.1.2 p.2)

structure Exterior (R J : Domain → Sphere) (m : ℤ) : Prop where
  fit : Fit J Tube (R '' OpenTube)ᶜ
  rule : ∀ s u, J (s,rim u) = R (u,rim (s + m • u))

theorem InSpace.exterior (q : InSpace R E F) (t : Lining F) (D : SlopeSquare F m) :
    ∃ J, Exterior R J m := by
  obtain ⟨G,g,w⟩ := t.exterior D
  have u : E '' (R '' OpenTube) = inside F := by
    rw [inside,up,← image_comp,← image_comp]
    exact EqOn.image_eq (fun _ m => q.agrees _ (open_tube m))
  have a : Fit E.symm (inside F)ᶜ (R '' OpenTube)ᶜ := by
    rw [← u,← E.image_compl]
    exact ⟨E.symm.continuous.continuousOn,(E.injective.bijOn_image).symm
      ⟨fun _ _ => E.apply_symm_apply _,fun _ _ => E.symm_apply_apply _⟩⟩
  refine ⟨E.symm ∘ G,a.comp g,fun s u => ?_⟩
  rw [comp_apply,w,E.symm_apply_eq]
  exact (q.agrees _ (rim_norm _).le).symm

theorem sweepTube_cont : Continuous sweepTube := by unfold sweepTube leaf; fun_prop

theorem sweepTube_maps : MapsTo sweepTube (windowT ×ˢ times) Tube :=
  fun _ i => leaf_bounds i.1.2 i.2

theorem sweepTube_image : sweepTube '' (windowT ×ˢ times) = Tube := by
  refine Subset.antisymm (image_subset_iff.mpr sweepTube_maps) ?_
  rintro ⟨s,z⟩ i
  obtain ⟨k,n,r,j,h⟩ := leaf_covers (show z ∈ slab from i)
  exact ⟨((s,k),r),⟨⟨mem_univ _,n⟩,j⟩,Prod.ext rfl h⟩

theorem Exterior.boundary (p : Exterior R J m) {a : ℝ → T} {H : R3 → Domain}
    (j : ∀ k ∈ spanI, leaf k r = rim (a k)) (h : ∀ k z, H (k,z) = (a k,z)) :
    (fun x => J (sweepTube (x,r))) '' windowT = (R ∘ H) '' flank := by
  apply Subset.antisymm
  · rintro _ ⟨⟨s,k⟩,⟨_,l⟩,rfl⟩
    refine ⟨(k,rim (s+m • a k)),⟨box_iff.mpr ⟨l,(rim_norm _).le⟩,rim_norm _⟩,?_⟩
    simp only [comp_apply,h,sweepTube,j _ l,p.rule]
  rintro _ ⟨⟨k,z⟩,⟨l,n⟩,rfl⟩
  obtain ⟨s,rfl⟩ := edge_iff.mpr (show ‖z‖ = 1 from n)
  have u : k ∈ spanI := (box_iff.mp l).1
  exact ⟨(s-m • a k,k),⟨mem_univ _,u⟩,by
    simp only [comp_apply,h,sweepTube,j _ u,p.rule,sub_add_cancel]⟩

theorem Exterior.between (p : Exterior R J m) :
    ∃ f, Between ((R ∘ west) '' flank) ((R ∘ east) '' flank) (R '' OpenTube)ᶜ f := by
  apply Between.param (p:=J ∘ sweepTube) (B:=windowT) (M:=fun z => |z.2| = 1)
    (isCompact_univ.prod isCompact_Icc)
    (p.fit.cont.comp sweepTube_cont.continuousOn sweepTube_maps)
    (p.boundary (a:=fun k => modOne ((3+k)/4)) (fun _ l => (leaf_ends l).1) (fun _ _ => rfl))
    (p.boundary (a:=fun k => modOne ((1-k)/4)) (fun _ l => (leaf_ends l).2) (fun _ _ => rfl))
    (by rw [image_comp,sweepTube_image,p.fit.image])
  rintro ⟨s,k⟩ l ⟨v,u⟩ j a i b n
  rw [comp_apply,comp_apply,p.fit.inj.eq_iff (sweepTube_maps ⟨l,i⟩) (sweepTube_maps ⟨j,n⟩)]
  simp only [sweepTube,Prod.mk.injEq,leaf_eq,and_assoc]

end
end Tame.Subdivision

end
