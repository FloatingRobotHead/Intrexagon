module

public import ArcAxes
public import PlaneUnique

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section

private theorem spans_with_normal {A B C n : Space} (nz : B - A ≠ 0)
    (off : C ∉ axisLine A (B - A)) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (a : H A = d) (b : H B = d) (c : H C = d) (hn : H n = 1) :
    Submodule.span ℝ {B - A, C - A, n} = ⊤ := by
  refine Arc.span_with_normal (H := H) (n := n) (u := B-A) (v := C-A)
    (hn.trans_ne one_ne_zero) (by simp [a,b]) (by simp [a,c]) nz off ?_ ?_ ?_
  all_goals exact Submodule.subset_span (by simp)

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

def Carries (K : Knot) (w : ℝ) (x : FrameBase τ) (P : Set Space) : Prop :=
  ∀ j, vertices K w x j ∈ P

theorem line_in_plane_of_two (co : CompletedForward K hw hs x)
    {P : Set Space} (p : P ∈ Support.planes K) {i j : Fin 4} (ij : i ≠ j)
    (a : vertices K w x i ∈ P) (b : vertices K w x j ∈ P) : Carries K w x P := by
  obtain ⟨H,d,t,n,rfl,_⟩ := p
  exact co.same_height ij H.toLinearMap (d := d) a b

theorem listed_of_collinear (good : GoodRear K hw hs x) (cf : CollinearFrame K hw hs x)
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (hn : H ≠ 0)
    (h : ∀ j, clock w x j ∈ interior (K.curve ⁻¹' {y | H y = d})) :
    {y | H y = d} ∈ Support.planes K := by
  let P := {y | H y = d}
  obtain ⟨a,b,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds (h 2))
  obtain ⟨u,inside,lt⟩ := exists_between up
  obtain ⟨s,hs',off⟩ : ∃ s ∈ Icc (clock w x 2) u, K.curve s ∉ through K (wz K hw hs x) := by
    by_contra! all
    exact good cf (rational_of_arc K _ inside all)
  have hi : s ∈ interior (K.curve ⁻¹' P) := sub ⟨lo.trans_le hs'.1,hs'.2.trans_lt lt⟩
  let t : Fin 3 → ℝ := ![clock w x 2,clock w x 3,s]
  have ht (i) : t i ∈ interior (K.curve ⁻¹' P) := by
    fin_cases i
    · exact h 2
    · exact h 3
    · exact hi
  have eq (i) : H (K.curve (t i)) = d :=
    (show t i ∈ K.curve ⁻¹' P from interior_subset (ht i))
  obtain ⟨n,unit⟩ := surjective_of_ne_zero_of_finrank_eq_one (K := ℝ) (by simp) hn 1
  refine ⟨LinearMap.toContinuousLinearMap H,d,t,n,rfl,unit,?_,eq,?_⟩
  · rw [wz_line] at off
    exact spans_with_normal (chord_ne K hw hs x) off H d (eq 0) (eq 1) (eq 2) unit
  intro i
  left
  filter_upwards [mem_interior_iff_mem_nhds.mp (ht i)] with u hu
  exact (show H (K.curve u) = d from hu).ge

end
end Tame.Ray.Box

end
