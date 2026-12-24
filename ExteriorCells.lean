module
public import PlaneCover
public import Saturate

@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial
noncomputable section

variable {F : Domain → R3} {S : Set PlaneTest} {x y : R3} {R : ℝ}

theorem outer_tube_closure (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    closure (F '' Tube)ᶜ = (F '' OpenTube)ᶜ := by
  have sub : F '' OpenTube ⊆ F '' Tube :=
    image_mono (fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  refine Subset.antisymm (closure_minimal (compl_subset_compl.mpr sub)
    (unit_open F cf hi ho).isClosed_compl) ?_
  intro x hx
  obtain ⟨_,_,_,H,c,z,out⟩ := radial_motion F cf hi ho
  let u : Radial.exterior F := ⟨x,hx⟩
  let path : I → R3 := fun t => H (t,u)
  have cont : Continuous path := c.comp (continuous_id.prodMk continuous_const)
  have good : path '' Ioc 0 1 ⊆ (F '' Tube)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact out t ht.1 u
  apply closure_mono good
  apply image_closure_subset_closure_image cont
  refine ⟨0,?_,z u⟩
  rw [closure_Ioc zero_ne_one]
  exact ⟨le_rfl,zero_le_one⟩

theorem exterior_cells (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (hs : S.Finite)
    (cover : ∀ z ∈ F '' Tube, z ∉ F '' OpenTube → ∃ p ∈ S, p.eval z = 0)
    (hx : x ∈ exterior F R) (hy : y ∈ Metric.closedBall (0:R3) R)
    (pos : ∀ p ∈ S, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ S, p.eval x ≤ 0 → p.eval y ≤ 0) :
    y ∈ exterior F R := by
  let := hs.fintype
  have o := (compact_tube.image cf).isClosed.isOpen_compl
  have sub : (F '' Tube)ᶜ ⊆ (F '' OpenTube)ᶜ :=
    compl_subset_compl.mpr (image_mono fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  refine ⟨hy,saturated_of_zero_sets (test := fun p : S => p.val.toAffineTest)
    (S := (F '' OpenTube)ᶜ) (U := {z | ∀ p ∈ S, p.eval z ≠ 0})
    (unit_open F cf hi ho).isClosed_compl ?_ ?_ x hx.2 y
    (fun p => pos _ p.property) (fun p => neg _ p.property)⟩
  · rw [← outer_tube_closure cf hi ho]
    exact closure_minimal (((PlaneTest.avoid hs).open_subset_closure_inter o).trans
      (closure_mono (inter_subset_inter_left _ subset_closure))) isClosed_closure
  intro z hz
  refine ⟨univ,fun w same => ⟨mem_univ _,fun m => ?_⟩⟩
  have away : w ∉ F '' Tube := by
    intro h
    obtain ⟨p,hp,e⟩ := cover _ h m
    exact hz p hp ((same ⟨p,hp⟩).mp e)
  exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (o.mem_nhds away) sub)

end
end WeakSakuma
end
