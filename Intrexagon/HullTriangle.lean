module

public import Intrexagon.HullExclusion
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

variable {S : Set Pt} {C V W X : Pt} {a b : ℝ}

theorem triangle (c : Convex ℝ S) (x : C ∈ S) (v : C+V ∈ S) (w : C+W ∈ S)
    (nz : det V W ≠ 0) : (interior S).Nonempty := by
  rw [c.interior_nonempty_iff_affineSpan_eq_top]
  have m := subset_affineSpan ℝ S x
  have step {T P : Pt} (u : C+T ∈ S) (a : ℝ) (p : P ∈ affineSpan ℝ S) :
      P + a • T ∈ affineSpan ℝ S := by
    have d := (affineSpan ℝ S).smul_vsub_vadd_mem a (subset_affineSpan ℝ S u) m p
    simpa only [vsub_eq_sub,vadd_eq_add,add_sub_cancel_left,add_comm] using d
  refine top_unique fun X _ => ?_
  rw [← resolve (C := C) nz X]
  exact step w _ (step v _ m)

theorem collinear (c : Convex ℝ S) (e : ¬(interior S).Nonempty)
    {U V W : Pt} (x : U ∈ S) (v : V ∈ S) (w : W ∈ S) : det (V-U) (W-U) = 0 := by
  by_contra nz
  exact e (triangle c x (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]) nz)

end
end Tame.Section

end
