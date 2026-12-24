module

public import Tame.TriangleTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
noncomputable section

def swapV (v : Coeff) : Coeff :=
  (1/v.1,v.2.1/v.1,v.2.2.1/v.1,v.2.2.2/v.1)

def swapD (v d : Coeff) : Coeff :=
  (-d.1/v.1,d.2.1-d.1*v.2.1/v.1,d.2.2.1-d.1*v.2.2.1/v.1,d.2.2.2-d.1*v.2.2.2/v.1)

theorem swap_order {v d : Coeff} (core : markerCore v d) (u : 0 < v.1) (dn : d.1 < 0) :
    Model.Ordered (cols (swapV v) (swapD v d)) := by
  obtain ⟨hv,hd,zw,wa⟩ := core
  have pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < y-d.1*x/v.1 :=
    sub_pos.mpr ((div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos dn hx) u).trans hy)
  have inner {x y X Y : ℝ} (h : x*Y > X*y) :
      x/v.1 * (Y-d.1*X/v.1) > X/v.1 * (y-d.1*x/v.1) := by
    apply sub_pos.mp
    convert div_pos (sub_pos.mpr h) u using 1
    ring
  have outer {y : ℝ} (hy : 0 < y) (x : ℝ) :
      1/v.1 * (y-d.1*x/v.1) > -d.1/v.1 * (x/v.1) := by
    apply sub_pos.mp
    convert div_pos hy u using 1
    ring
  exact direct_order
    ⟨⟨⟨div_pos hv.1 u, div_pos hv.2.1 u, div_pos hv.2.2 u⟩,
      ⟨pos hv.1 hd.1, pos hv.2.1 hd.2.1, pos hv.2.2 hd.2.2⟩, inner zw, inner wa⟩,
      one_div_pos.mpr u, outer hd.1 _⟩ (div_pos (neg_pos.mpr dn) u)

end
end Tame.Triangle

namespace Tame.Triangle
noncomputable section
variable {v d : Coeff} {E M Q F G' T' : Space}

theorem normal_swapV (hv : Normal v) (hu : v.1 ≠ 0) : Normal (swapV v) := by
  unfold Normal at hv
  simp only [Normal, swapV]
  calc
    _ = (-1 + v.2.1 + v.2.2.1 - v.2.2.2) / v.1 := by ring
    _ = 1 := (div_eq_one_iff_eq hu).mpr (by linarith)

theorem normal_swapD (hv : Normal v) (hd : Normal d) (hu : v.1 ≠ 0) :
    Normal (swapD v d) := by
  have h := normal_swapV hv hu
  simp only [Normal, swapV, swapD] at h hd ⊢
  calc
    _ = d.2.1 + d.2.2.1 - d.2.2.2 -
        d.1 * (-(1/v.1) + v.2.1/v.1 + v.2.2.1/v.1 - v.2.2.2/v.1) := by ring
    _ = 1 := by rw [h]; linarith

theorem point_swapV (hq : Q = point E M F G' v) (hu : v.1 ≠ 0) :
    point E Q F G' (swapV v) = M := by
  rw [hq]
  calc
    _ = (1/v.1 * v.1) • M := by simp only [point, swapV]; module
    _ = M := by rw [div_mul_cancel₀ _ hu, one_smul]

theorem point_swapD (hq : Q = point E M F G' v) (ht : T' = point E M F G' d)
    (hu : v.1 ≠ 0) : point E Q F G' (swapD v d) = T' := by
  rw [hq, ht]
  calc
    _ = (-d.1/v.1 * v.1) • M + d.2.1 • G' + d.2.2.1 • F - d.2.2.2 • E := by
      simp only [point, swapD]
      module
    _ = _ := by rw [div_mul_cancel₀ _ hu]; rfl

theorem swap_span (span : Submodule.span ℝ {M-E,F-E,G'-E} = ⊤)
    (hq : Q = point E M F G' v) (hv : Normal v) (hu : v.1 ≠ 0) :
    Submodule.span ℝ {Q-E,F-E,G'-E} = ⊤ := by
  let S := Submodule.span ℝ {Q-E,F-E,G'-E}
  have q : Q-E ∈ S := Submodule.subset_span (by simp)
  have f : F-E ∈ S := Submodule.subset_span (by simp)
  have g : G'-E ∈ S := Submodule.subset_span (by simp)
  have m : M-E ∈ S := by
    apply (S.smul_mem_iff (neg_ne_zero.mpr hu)).mp
    have eq : (-v.1) • (M-E) = Q-E - v.2.1 • (G'-E) - v.2.2.1 • (F-E) := by
      have ha : v.2.2.2 = -v.1 + v.2.1 + v.2.2.1 - 1 := by
        unfold Normal at hv
        linarith
      rw [hq,point,ha]
      module
    rw [eq]
    exact S.sub_mem (S.sub_mem q (S.smul_mem _ g)) (S.smul_mem _ f)
  apply top_unique
  rw [← span]
  exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨m,Set.insert_subset_iff.mpr
    ⟨f,Set.singleton_subset_iff.mpr g⟩⟩)

theorem swap_trefoil (span : Submodule.span ℝ {M-E,F-E,G'-E} = ⊤)
    (hq : Q = point E M F G' v) (ht : T' = point E M F G' d)
    (hv : Normal v) (hd : Normal d) (hu : v.1 ≠ 0)
    (ord : Model.Ordered (cols (swapV v) (swapD v d))) :
    Minor.Certified ![E,Q,M,F,G',T'] :=
  coefficient_certificate (swap_span span hq hv hu)
    (normal_swapV hv hu) (normal_swapD hv hd hu) ord
    (point_swapV hq hu).symm (point_swapD hq ht hu).symm

end
end Tame.Triangle

namespace Tame.Triangle
open Filter Topology

end Tame.Triangle

namespace Tame.Realization
open Set Filter Topology
noncomputable section

end
end Tame.Realization

namespace Tame.Realization
open Set Filter Topology
noncomputable section

end
end Tame.Realization

namespace Tame.Triangle
open Filter Topology
noncomputable section

end
end Tame.Triangle

namespace Tame.Triangle
open Filter Topology
noncomputable section

end
end Tame.Triangle

end
