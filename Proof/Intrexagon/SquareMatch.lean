module

public import Intrexagon.SquareCuff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F : Plane ≃ₜ Plane} {f g : Plane → ℝ}
open Tame.Cut
variable {S : Set R3} {d e u : Plane → R3}

theorem Act.disk (h : Act F) (p : Disk d) : Disk (d ∘ F) :=
  ⟨p.cont.comp F.continuous.continuousOn h.slab,p.inj.comp F.injective.injOn h.slab,
    p.pl.comp (h.pl.mono (subset_univ _)) h.slab⟩

theorem Act.side (h : Act F) (q : Divide S d e) : Divide S d (e ∘ F) := by
  refine ⟨⟨q.a,h.disk q.b,fun x m => (q.eq m).trans (congrArg e (h.rim m).symm),
    q.dis.mono_right ?_⟩,?_⟩
  · rw [image_comp]
    exact image_mono (show F '' Poly.inner ⊆ Poly.inner from image_subset_iff.mpr fun _ m => h.preserve m)
  rw [panel, panel,image_comp,h.fit.image]
  exact q.union

theorem Act.surface (h : Act F) (q : Divide S d e) :
    ∃ g, Fit g S S ∧ Form S g ∧ EqOn g id (panel d) ∧ ∀ x ∈ WeakSakuma.slab, g (e x) = e (F x) := by
  have r := h.side q
  obtain ⟨g,a,b⟩ := q.toPair.map_on r.toPair
  obtain ⟨c,p,i,m⟩ := q.toPair.transport r.toPair a b
  rw [← r.union] at m
  rw [← q.union] at c p i m
  exact ⟨g,⟨c,by simpa only [m] using i.bijOn_image⟩,p,
    by rintro _ ⟨x,k,rfl⟩; exact a x k,b⟩

theorem common_branch (p : Round S) (i : Disk d) (j : Disk e)
    (m : panel d ⊆ S) (n : panel e ⊆ S) (t : (face d ∩ face e).Nonempty) :
    ∃ x ∈ Poly.inner, ∃ y ∈ Poly.inner, ∃ L : Plane →ₗ[ℝ] Plane,
      Injective L ∧ ∀ᶠ z in 𝓝 (0:Plane), d (x+z) = e (y+L z) := by
  obtain ⟨_,⟨u,b,rfl⟩,w⟩ := t
  have l := p.surface.disk j n _ w
  have r : Tendsto d (𝓝 u) (𝓝[S] (d u)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (i.cont.continuousAt (slab_nhds b)) ((eventually_mem_set.mpr (slab_nhds b)).mono
        (fun x h => m (mem_image_of_mem d h)))
  obtain ⟨B,q,o,a⟩ := _root_.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds b)
    (show d ⁻¹' face e ∈ 𝓝 u from r l))
  have s : B ⊆ slab := fun _ t => inner_slab (q t).1
  have k : MapsTo d B (panel e) := fun _ h => face_sub _ (q h).2
  let g := invFunOn e slab
  have f := (fit_disk j).inverse slab_compact
  have z : Form B (g ∘ d) := (form_inverse j).comp (i.pl.mono s) k
  obtain ⟨A,D,H,O,⟨x,mx⟩,eq⟩ := z.branch (f.cont.comp (i.cont.mono s) k) o ⟨_,a⟩ Subset.rfl
  have ni : Injective A := affine_inj (D := D)
    (((f.inj.comp (i.inj.mono s) k).mono H).congr eq) (O.mem_nhds mx)
  obtain ⟨y,r0,c⟩ := (q (H mx)).2
  have ey : A x = y := by
    rw [← eq mx,comp_apply,← c]
    exact (fit_disk j).left (inner_slab r0)
  refine ⟨x,(q (H mx)).1,y,r0,A.linear,A.linear_injective_iff.mpr ni,?_⟩
  have t0 : Tendsto (fun z => x+z) (𝓝 0) (𝓝 x) := by
    have ct : Continuous (fun z => x+z) := continuous_const.add continuous_id
    simpa only [add_zero] using ct.tendsto 0
  filter_upwards [t0.eventually (O.eventually_mem mx)] with z h
  have ea : A (x+z) = y + A.linear z := by
    rw [← ey]
    have ae (u) : A u = A.linear u + A 0 := congrFun A.decomp u
    rw [ae (x+z),ae x,map_add]
    abel
  rw [← ea,← eq h]
  exact ((fit_disk j).right (k (H h))).symm

end
end Tame.Square

end
