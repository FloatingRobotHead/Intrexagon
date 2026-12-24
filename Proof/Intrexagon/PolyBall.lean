module

public import Intrexagon.PolyFlat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section
open scoped OnePoint
variable {S : Set R3} {f : R3 → R3} {x : Plane}

theorem affine_match (a : Plane →ᵃ[ℝ] Plane) (i : Injective a) :
    ∃ E : Plane ≃ₜ Plane, ∀ x, E (a x) = x := by
  have inj := a.linear_injective_iff.mpr i
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj
  let U := (LinearEquiv.ofBijective a.linear ⟨inj,sur⟩).toContinuousLinearEquiv.toHomeomorph
  refine ⟨(Homeomorph.subRight (a 0)).trans U.symm,fun z => ?_⟩
  change U.symm (a z - a 0) = z
  rw [show a z = a.linear z + a 0 from congrFun a.decomp z,add_sub_cancel_right]
  exact U.symm_apply_apply _

theorem top_mem (h : x ∈ slab) : ((1,x) : R3) ∈ cube := by
  rw [cube_iff,Prod.norm_mk,Real.norm_eq_abs,abs_one,max_eq_left h]

theorem top_patch (z : Shell) (a : z.val.1 = 1) (b : z.val.2 ∈ inner) :
    ∀ᶠ y in 𝓝 z, y.val.1 = 1 := by
  have p : 0 < z.val.1 := a.symm ▸ one_pos
  filter_upwards [(continuous_subtype_val.fst.tendsto z).eventually (lt_mem_nhds p),
    (continuous_subtype_val.snd.tendsto z).eventually (isOpen_ball.mem_nhds b)] with y m n
  have j := Brown.unit y
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos m] at j
  exact ((max_choice y.val.1 ‖y.val.2‖).resolve_right
    (fun e => (inner_iff.mp n).ne (e.symm.trans j))).symm.trans j

theorem Param.top (p : Param f S) :
    ∃ (B : Set Plane) (H : R3 ≃ₜ R3), IsOpen B ∧ B.Nonempty ∧ B ⊆ inner ∧
      ∀ y ∈ B, H (f (1,y)) = (0,y) ∧ Sides.LocalPlane S H (f (1,y)) := by
  let d (y : Plane) := f (1,y)
  have t : MapsTo (fun y : Plane => ((1,y):R3)) slab cube := fun _ l => top_mem l
  have w : Disk d :=
    ⟨p.cont.comp (continuous_const.prodMk continuous_id).continuousOn t,
      p.inj.comp (fun _ _ _ _ e => congrArg Prod.snd e) t,
      p.pl.comp ((Writes.const slab id _).prod (Writes.ident slab id)) t⟩
  obtain ⟨E,b,_,q⟩ := p.round.chart (p.sub (top_mem (inner_slab zero_inner)))
  have c := w.cont.continuousAt (slab_nhds zero_inner)
  have s : ∀ᶠ y in 𝓝 (0:Plane), y ∈ inner ∧ Sides.LocalPlane S E (d y) := by
    exact (isOpen_ball.eventually_mem zero_inner).and (c.tendsto.eventually
      (eventually_eventually_nhds.mpr q))
  obtain ⟨D,g,o,m⟩ := _root_.mem_nhds_iff.mp s
  have l : D ⊆ slab := fun _ h => inner_slab (g h).1
  let G (x : Plane) := (E (d x)).2
  have k : Form slab G :=
    (Form.comp (show Form S E from b.1 S p.round.compact) w.pl (p.sub.comp t)).snd
  have z : ContinuousOn G slab := (E.continuous.comp_continuousOn w.cont).snd
  obtain ⟨a,B,j,u,⟨x,h⟩,e⟩ := Form.branch k z o ⟨_,m⟩ l
  have Z (y) (r : y ∈ B) : (E (d y)).1 = 0 :=
    (g (j r)).2.self_of_nhds.mp (p.sub (t (l (j r))))
  have i : Injective a := by
    refine affine_inj (D := B) ?_ (u.mem_nhds h)
    intro y r v n eq
    exact w.inj (l (j r)) (l (j n)) (E.injective
      (Prod.ext ((Z y r).trans (Z v n).symm) ((e r).trans (eq.trans (e n).symm))))
  obtain ⟨F,v⟩ := affine_match a i
  let H := E.trans ((Homeomorph.refl ℝ).prodCongr F)
  refine ⟨B,H,u,⟨x,h⟩,fun _ a => (g (j a)).1,fun y r => ⟨?_,(g (j r)).2⟩⟩
  exact Prod.ext (Z y r) ((congrArg F (e r)).trans (v y))

theorem Param.standard (p : Param f S) : Coat.StandardFace (cube.domRestrict f) := by
  have e : range (cube.domRestrict f) = S := (range_domRestrict _ _).trans p.eq
  have i := (continuousOn_iff_continuous_domRestrict.mp p.cont).isClosedEmbedding
    (fun x y h => Subtype.ext (p.inj x.property y.property h))
  obtain ⟨B,H,u,⟨x,h⟩,s,b⟩ := p.top
  let z : Shell := ⟨(1,x),top_mem (inner_slab (s h))⟩
  refine ⟨i.isEmbedding,by rw [e]; exact p.round.flat,z,H,?_,by rw [e]; exact (b x h).2⟩
  filter_upwards [top_patch z rfl (s h),
    (continuous_subtype_val.snd.tendsto z).eventually (u.mem_nhds h)] with y t a
  refine ⟨t,?_⟩
  change H (f y.val) = _
  exact (congrArg (fun w => H (f w)) (show y.val = (1,y.val.2) from Prod.ext t rfl)).trans (b _ a).1

abbrev World := OnePoint R3

theorem Param.ball (p : Param f S) :
    ∃ H : World ≃ₜ World, ∀ x ∈ cube, H ↑(f x) = ↑x := by
  have r : 1 < Module.finrank ℝ R3 := lt_of_lt_of_le (by decide : 1 < 3) r3_dim
  obtain ⟨H,d⟩ := Coat.schoenflies p.standard r r
  exact ⟨H,fun x h => d ⟨x,h⟩⟩

end
end Tame.Poly

end
