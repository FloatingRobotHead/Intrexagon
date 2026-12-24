module

public import Intrexagon.MatchFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v : ℝ} {e : Plane → R3} {h j : Sphere → Sphere} {x y : R3} {z : Plane}

def lo (x : R3) : R3 := ((x.1-1)/2,x.2)
def hi (x : R3) : R3 := ((1-x.1)/2,x.2)
def rev (x : R3) : R3 := (-x.1,x.2)

theorem lo_cont : Continuous lo := by unfold lo; fun_prop
theorem hi_cont : Continuous hi := by unfold hi; fun_prop
theorem rev_cont : Continuous rev := by unfold rev; fun_prop

theorem lo_inj : Injective lo := by
  intro x y e
  have a : (x.1-1)/2 = (y.1-1)/2 := congrArg Prod.fst e
  exact Prod.ext (by linarith) (by have v := congrArg Prod.snd e; exact v)

theorem hi_inj : Injective hi := by
  intro x y e
  have a : (1-x.1)/2 = (1-y.1)/2 := congrArg Prod.fst e
  exact Prod.ext (by linarith) (by have v := congrArg Prod.snd e; exact v)

theorem rev_rev (x) : rev (rev x) = x := by simp [rev]
theorem rev_fit {D : Set R3} (u : MapsTo rev D D) : Fit rev D D :=
  ⟨rev_cont.continuousOn,u,(show Involutive rev from rev_rev).injective.injOn,
    fun _ i => ⟨_,u i,rev_rev _⟩⟩

theorem rev_cube : Fit rev cube cube := rev_fit fun x m => by
  simpa [cube,rev,Prod.norm_def] using m

theorem rev_box : Fit rev box box := rev_fit fun x m => by
  simpa [box,rev,Prod.norm_def] using m

theorem lo_fit : Fit lo box (lo '' box) := Fit.inclusion lo_cont.continuousOn lo_inj.injOn
theorem hi_fit : Fit hi box (hi '' box) := Fit.inclusion hi_cont.continuousOn hi_inj.injOn

theorem rev_axis : rev '' axis = axis := by
  have a : MapsTo rev axis axis := by
    rintro _ ⟨s,⟨i,j⟩,rfl⟩
    exact ⟨-s,⟨by linarith,by linarith⟩,rfl⟩
  exact Subset.antisymm a.image_subset fun x i => ⟨_,a i,rev_rev _⟩

private theorem cover_slices (B : Set Plane) :
    lo '' (spanI ×ˢ B) ∪ hi '' (spanI ×ˢ B) = spanI ×ˢ B := by
  apply Subset.antisymm
  · rintro _ (⟨x,⟨⟨a,b⟩,h⟩,rfl⟩ | ⟨x,⟨⟨a,b⟩,h⟩,rfl⟩) <;>
      exact ⟨⟨by dsimp [lo,hi]; linarith,by dsimp [lo,hi]; linarith⟩,h⟩
  rintro x ⟨⟨a,b⟩,h⟩
  rcases le_total x.1 0 with i|i
  · exact Or.inl ⟨(2*x.1+1,x.2),⟨⟨by dsimp; linarith,by dsimp; linarith⟩,h⟩,
      Prod.ext (by dsimp [lo]; ring) rfl⟩
  exact Or.inr ⟨(1-2*x.1,x.2),⟨⟨by dsimp; linarith,by dsimp; linarith⟩,h⟩,
      Prod.ext (by dsimp [hi]; ring) rfl⟩

theorem cover_box : lo '' box ∪ hi '' box = box := by
  rw [show box = spanI ×ˢ slab from Set.ext fun _ => box_iff,cover_slices]

theorem lo_box : MapsTo lo box box :=
  mapsTo_iff_image_subset.mpr (subset_union_left.trans cover_box.subset)

theorem hi_box : MapsTo hi box box :=
  mapsTo_iff_image_subset.mpr (subset_union_right.trans cover_box.subset)

theorem cover_axis : lo '' axis ∪ hi '' axis = axis := by
  have a : axis = spanI ×ˢ ({0} : Set Plane) := by
    ext ⟨x,y⟩
    simp [axis,ax,eq_comm]
  rw [a,cover_slices]

theorem overlap_box (i : x ∈ box) (j : y ∈ box) (e : lo x = hi y) :
    x = y ∧ ∃ z ∈ slab, x = (1,z) := by
  have a := (box_iff.mp i).1.2
  have b := (box_iff.mp j).1.2
  have c : (x.1-1)/2 = (1-y.1)/2 := congrArg Prod.fst e
  exact ⟨Prod.ext (by linarith) (by have v := congrArg Prod.snd e; exact v),x.2,(box_iff.mp i).2,Prod.ext (by dsimp; linarith) rfl⟩

theorem lo_rest (z) : lo (Square.rest z) = Poly.down z := by
  refine Prod.ext ?_ rfl
  simp only [lo,Square.rest,down,halfShell]; ring

theorem hi_rest (z) : hi (Square.rest z) = Poly.up z := by
  refine Prod.ext ?_ rfl
  simp only [hi,Square.rest,Poly.up,halfShell]; ring

end
end Tame.Matching

end
