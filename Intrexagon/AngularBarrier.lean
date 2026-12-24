module

public import Intrexagon.AngularOpponent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r : ℝ} {F : Set ℝ} {A B : Pt}
  {H U : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {σ : ℝ}
open Engulf
variable {S R' : Set ℝ} {m : ℝ}

theorem tighten (r : F.σ = 1) (d : Level.Bond J K p i j)
    (l : S ∈ 𝓝 i) (u : R' ∈ 𝓝 j) (n : 0 ≤ m) (o : (proj J K p i).2 ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ R', front J K p x ∧ front J K p y ∧
      alt J K p x < alt J K p y ∧ ConeBound (look J F.a F.b) K p m x y) :
    ∃ U, Side U (proj J K p i) ∧ F.Descends U ∧
      (∀ᶠ x in 𝓝 i, proj J K p x ∈ closure U) ∧
      (∀ᶠ y in 𝓝 j, proj J K p y ∉ U ∧
        (proj J K p y ∈ closure U → proj J K p y ∈ weak J K p (ordinary J K p))) := by
  have y := (d.low.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne o
  obtain ⟨a,va,k⟩ := inner_box (inter_mem l y)
  obtain ⟨b,vb,z⟩ := inner_box u
  have e (x) (mx : x ∈ Graph.times a) (y) (my : y ∈ Graph.times b) :=
    h x (interior_subset (k mx)).1 y (interior_subset (z my))
  let A := proj J K p '' Graph.times a
  let B := proj J K p '' Graph.times b
  let H := shear F.a F.b
  have ma := mem_of_mem_nhds va
  have mb := mem_of_mem_nhds vb
  have ca : IsCompact A := isCompact_Icc.image_of_continuousOn (f := proj J K p)
    (fun _ m => (show ContinuousAt (proj J K p) _ from
      ((e _ m j mb).1.near tendsto_const_nhds tendsto_id).2.2).continuousWithinAt)
  have cb : IsCompact B := isCompact_Icc.image_of_continuousOn (f := proj J K p)
    (fun _ m => (show ContinuousAt (proj J K p) _ from
      ((e i ma _ m).2.1.near tendsto_const_nhds tendsto_id).2.2).continuousWithinAt)
  have ax : proj J K p i ∈ A := mem_image_of_mem _ ma
  have bx : proj J K p i ∈ B := d.same.symm ▸ (show proj J K p j ∈ B from mem_image_of_mem _ mb)
  have c : Cone (H '' A) (H '' B) m := by
    rintro _ ⟨_,⟨x,f,rfl⟩,rfl⟩ _ ⟨_,⟨y,g,rfl⟩,rfl⟩
    simpa only [ConeBound,proj_look] using (e _ f _ g).2.2.2
  obtain ⟨g,q⟩ := c.tight n (lt_add_one _) (ca.image (cont_shear _ _))
    (cb.image (cont_shear _ _)) ⟨_,mem_image_of_mem _ ax⟩ ⟨_,mem_image_of_mem _ bx⟩
  obtain ⟨U,side,t,v,d',eq⟩ := downward r q ax bx
  refine ⟨U,side,t,?_,?_⟩
  · filter_upwards [va] with x m using v (mem_image_of_mem _ m)
  filter_upwards [vb] with y m'
  have b' := mem_image_of_mem (proj J K p) m'
  refine ⟨disjoint_left.mp d' b',?_⟩
  intro k'
  obtain ⟨x,mx,ex⟩ := eq ⟨b',k'⟩
  obtain ⟨fi,fj,lt,_⟩ := e _ mx _ m'
  have vi := mem_interior_iff_mem_nhds.mp (k mx)
  have vj := mem_interior_iff_mem_nhds.mp (z m')
  refine ⟨x,(interior_subset (k mx)).2,y,⟨fi,fj,ex,lt⟩,
    no_full (a := F.a) (m := m) F.nz one_ne_zero ?_,ex⟩
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually (eventually_mem_set.mpr vi),
    (continuous_snd.tendsto (x,y)).eventually (eventually_mem_set.mpr vj)] with w x y
  rw [one_mul]
  exact (h _ x.1 _ y).2.2.2

end Axis
end
end Tame.Angle

end
