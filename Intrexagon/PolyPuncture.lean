module

public import Intrexagon.PolyNest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

namespace Hole

variable {d g : Plane → R3} (h : Hole) {x y : Plane}

def blend (d g : Plane → R3) (x : Plane) :=
  if ‖x‖ ≤ 1/2 then g ((2:ℝ) • x) else d (h.ringMap x)

abbrev core := {x : Plane | ‖x‖ ≤ 1/2}

theorem core_double (a : x ∈ core) : (2:ℝ) • x ∈ slab := by
  change ‖(2:ℝ) • x‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith [show ‖x‖ ≤ 1/2 from a]

theorem core_cover : slab = core ∪ band := by
  ext x
  simp only [slab,mem_ofPred_eq,core,band,mem_union]
  grind

theorem blend_core (d g) (a : x ∈ core) : h.blend d g x = g ((2:ℝ) • x) := ite_eq_left a

theorem blend_ring (p : Pair d g) (a : x ∈ band) : h.blend d g x = d (h.ringMap x) := by
  rcases a.1.eq_or_lt with t|t
  · rw [h.blend_core _ _ t.ge,h.ring_inner t.symm]
    apply p.eq.symm
    rw [← annDir_half t.symm]
    exact dir_edge a
  exact ite_eq_right (not_le.mpr t)

theorem cont (p : Pair d g) : ContinuousOn (h.blend d g) slab := by
  rw [core_cover]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_norm continuous_const) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  · exact (p.b.cont.comp (continuous_const_smul (2:ℝ)).continuousOn (fun _ m =>
      core_double m)).congr fun _ m => h.blend_core d g m
  exact (p.a.cont.comp h.ring_cont.continuousOn h.ring_into).congr fun _ m => h.blend_ring p m

theorem inj (p : Pair d g) : InjOn (h.blend d g) slab := by
  have apart (x y) (a : x ∈ core) (b : y ∈ slab) (n : 1/2 < ‖y‖) :
      h.blend d g x ≠ h.blend d g y := by
    rw [h.blend_core _ _ a,h.blend_ring p ⟨n.le,b⟩]
    intro e
    exact disjoint_left.mp p.miss ⟨y |> h.ringMap,h.ring_in ⟨n.le,b⟩ n,e.symm⟩
      (mem_image_of_mem g (core_double a))
  intro x a y b e
  rcases le_or_gt ‖x‖ (1/2) with l|l <;> rcases le_or_gt ‖y‖ (1/2) with t|t
  · rw [h.blend_core _ _ l,h.blend_core _ _ t] at e
    exact (smul_right_inj (by norm_num : (2:ℝ) ≠ 0)).mp (p.b.inj (core_double l) (core_double t) e)
  · exact (apart x y l b t e).elim
  · exact (apart y x t a l e.symm).elim
  rw [h.blend_ring p ⟨l.le,a⟩,h.blend_ring p ⟨t.le,b⟩] at e
  exact h.ring_inj ⟨l.le,a⟩ ⟨t.le,b⟩ (p.a.inj
    (h.ring_into ⟨l.le,a⟩) (h.ring_into ⟨t.le,b⟩) e)

theorem inside (p : Pair d g) :
    h.blend d g '' slab ⊆ (d '' slab ∪ g '' slab) \ {d h.u} := by
  have u : h.u ∈ inner := inner_iff.mpr (by linarith [h.pos,h.room])
  nth_rw 1 [core_cover]
  rw [image_union]
  apply union_subset
  · rintro _ ⟨x,a,rfl⟩
    rw [h.blend_core _ _ a]
    have t := mem_image_of_mem g (core_double a)
    exact ⟨Or.inr t,fun e => disjoint_left.mp p.miss (mem_image_of_mem d u)
      (by rw [← show g ((2:ℝ) • x) = d h.u from e]; exact t)⟩
  rintro _ ⟨x,a,rfl⟩
  rw [h.blend_ring p a]
  exact ⟨Or.inl (mem_image_of_mem d (h.ring_into a)),
    fun e => h.ring_miss a (p.a.inj (h.ring_into a) (inner_slab u) e)⟩

theorem large (p : Pair d g) : d '' (slab \ ball h.u h.r) ∪ g '' slab ⊆ h.blend d g '' slab := by
  rintro _ (⟨x,⟨a,m⟩,rfl⟩ | ⟨x,a,rfl⟩)
  · obtain ⟨y,b,e⟩ := h.ring_cover a (le_of_not_gt m)
    exact ⟨y,b.2,by rw [h.blend_ring p b,e]⟩
  have c : (1/2:ℝ) • x ∈ core := by
    change ‖(1/2:ℝ) • x‖ ≤ 1/2
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [show ‖x‖ ≤ 1 from a]
  exact ⟨_,(show ‖(1/2:ℝ) • x‖ ≤ 1/2 from c).trans (by norm_num : (1:ℝ)/2 ≤ 1),
    by rw [h.blend_core _ _ c,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]⟩

theorem boundary (p : Pair d g) : Polygonal (range (h.blend d g ∘ rim)) := by
  refine polygon_edge ?_ ((h.cont p).mono rim_subset_slab)
  let k (x : Plane) := h.u + h.r • x
  have a : Form edge k := (Writes.const edge id h.u).add ((Writes.ident edge id).smul h.r)
  refine (p.a.pl.comp a ?_).congr ?_
  · intro x m
    rw [show k x = h.ringMap x from (h.ring_outer m).symm]
    exact h.ring_into ⟨by rw [edge_iff.mp m]; norm_num,rim_subset_slab m⟩
  intro x m
  rw [h.blend_ring p ⟨by rw [edge_iff.mp m]; norm_num,rim_subset_slab m⟩,h.ring_outer m]

end Hole
end
end Tame.Poly

end
