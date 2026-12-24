module

public import Intrexagon.AngularChord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p a b c d k x y z u v w r s : ℝ} {I : Set ℝ} {A B : Pt}

structure Ratio (r M s : ℝ) : Prop where
  left : 0 < r*s
  right : 0 < (1-r)*(1-s)
  bound : |s| < M

open AffineMap

def Tested (I : Set ℝ) (f : ℝ → ℝ) (r M : ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, ∃ s, Ratio r M s ∧
    s*(1-s)*(f (lineMap x y s) - lineMap (f x) (f y) s) ≤ 0

variable {f : ℝ → ℝ} {M : ℝ}

theorem Tested.inner (h : Tested I f r M) (pr : 0 ≤ r) (sr : r ≤ 1) :
    Inside I f := by
  intro x hx y hy lt l q
  obtain ⟨s,u,k⟩ := h x hx y hy
  have a := pos_of_mul_pos_right u.left pr
  have b := pos_of_mul_pos_right u.right (sub_nonneg.mpr sr)
  refine ⟨_,⟨(left_lt_lineMap_iff_pos lt).mpr a,
    (lineMap_lt_right_iff_lt_one lt).mpr (sub_pos.mp b)⟩,?_⟩
  apply (sub_nonpos.mp (nonpos_of_mul_nonpos_right k (mul_pos a b))).trans
  simpa using lineMap_mono_endpoints l q a.le (sub_pos.mp b).le

theorem Tested.negative (h : Tested I f r M) (pr : r < 0) : Rise I f M := by
  intro x hx y hy lt l
  obtain ⟨s,u,k⟩ := h x hx y hy
  have a := neg_of_mul_pos_right u.left pr.le
  have b := sub_pos.mpr (a.trans zero_lt_one)
  refine ⟨_,⟨lineMap_mono lt.le (abs_lt.mp u.bound).1.le,
    (lineMap_le_left_iff_nonpos lt).mpr a.le⟩,?_⟩
  apply lt_of_lt_of_le _ (sub_nonneg.mp (nonneg_of_mul_nonpos_right k
    (mul_neg_of_neg_of_pos a b)))
  rw [lineMap_apply_ring']
  exact lt_add_of_pos_left _ (mul_pos_of_neg_of_neg a (sub_neg.mpr l))

theorem Tested.flip (h : Tested I f r M) : Tested I f (1-r) (1+M) := by
  intro x hx y hy
  obtain ⟨s,u,k⟩ := h y hy x hx
  have b : |1-s| < 1+M := (abs_sub _ _).trans_lt (by simpa using add_lt_add_right u.bound 1)
  refine ⟨1-s,⟨u.right,by simpa using u.left,b⟩,?_⟩
  rwa [lineMap_apply_one_sub,lineMap_apply_one_sub,sub_sub_cancel,mul_comm (1-s)]

theorem Tested.convex (h : Tested I f r M) (c : Continuous f) (v : Convex ℝ I) :
    ConvexOn ℝ I f := by
  apply LinearOrder.convexOn_of_lt v
  intro x hx y hy _ a b ha hb ab
  let L : ℝ →ᵃ[ℝ] ℝ := lineMap x y
  let G : ℝ →ᵃ[ℝ] ℝ := lineMap (f x) (f y)
  let g := fun t => f (L t) - G t
  have e : Continuous g := by simp only [g,L,G,lineMap_apply_ring]; fun_prop
  have test : Tested (Icc 0 1) g r M := by
    intro u m w n
    obtain ⟨s,t,k⟩ := h (L u) (v.lineMap_mem hx hy m) (L w) (v.lineMap_mem hx hy n)
    refine ⟨s,t,?_⟩
    unfold g
    have d := lineMap_vsub_lineMap (f (L u)) (f (L w)) (G u) (G w) s
    simp only [vsub_eq_sub] at d
    rw [L.apply_lineMap,G.apply_lineMap,← d,sub_sub_sub_cancel_right]
    exact k
  have j : b ∈ Ioo (0:ℝ) 1 := ⟨hb,ab ▸ lt_add_of_pos_left b ha⟩
  have l : g 0 ≤ 0 := by simp [g,L,G]
  have q : g 1 ≤ 0 := by simp [g,L,G]
  have t : g b ≤ 0 := by
    rcases lt_or_ge r 0 with hr|hr
    · exact (test.negative hr).nonpos e Subset.rfl j l q
    rcases lt_or_ge 1 r with sr|sr
    · exact (test.flip.negative (sub_neg.mpr sr)).nonpos e Subset.rfl j l q
    exact (test.inner hr sr).nonpos e Subset.rfl j l q
  simpa only [L,G,lineMap_apply_module,sub_eq_of_eq_add ab.symm] using sub_nonpos.mp t

end
end Tame.Angle

end
