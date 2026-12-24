module

public import Intrexagon.SupportFace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

theorem chord_cross (d : det (y-t) (A-t) * det (y-t) (B-t) < 0) :
    ∃ u ∈ openSegment ℝ A B, det (y-t) (u-t) = 0 := by
  suffices (0:ℝ) ∈ openSegment ℝ (det (y-t) (A-t)) (det (y-t) (B-t)) by
    rw [← det_segment] at this
    exact this
  rcases mul_neg_iff.mp d with h|h
  · rw [openSegment_symm]
    exact Ioo_subset_openSegment ⟨h.2,h.1⟩
  exact Ioo_subset_openSegment h

theorem SupportsAt.lock (s : SupportsAt H t φ) (c : Convex ℝ H)
    (n : (interior H).Nonempty) (a : A ∈ H) (b : B ∈ H)
    (m : t ∈ openSegment ℝ A B) (ab : A ≠ B) :
    ∀ᶠ w : Pt × Pt in 𝓝 (A,B), w.1 ∈ H → w.2 ∈ H →
      ∀ v ∈ openSegment ℝ w.1 w.2, v ∉ interior H → φ w.1 = φ t ∧ φ w.2 = φ t := by
  obtain ⟨y,my⟩ := n
  have ne : y ≠ t := fun e => (s.lt y my).ne (congrArg φ e)
  have lt := s.lt y my
  have old := s.both a b m rfl
  let f (w : Pt × Pt) := det (y-t) (w.1-t) * det (y-t) (w.2-t)
  have cf : Continuous f := by unfold f det; fun_prop
  have x : ∀ᶠ w in 𝓝 (A,B), f w < 0 :=
    (cf.tendsto _).eventually (gt_mem_nhds (s.cross a b m ab my))
  have a' : ∀ᶠ w : Pt × Pt in 𝓝 (A,B), φ y < φ w.1 :=
    ((φ.continuous.comp continuous_fst).tendsto _).eventually (lt_mem_nhds (lt.trans_eq old.1.symm))
  have b' : ∀ᶠ w : Pt × Pt in 𝓝 (A,B), φ y < φ w.2 :=
    ((φ.continuous.comp continuous_snd).tendsto _).eventually (lt_mem_nhds (lt.trans_eq old.2.symm))
  filter_upwards [x,a',b'] with w d la lb ma mb v mv out
  obtain ⟨z,mz,hz⟩ := chord_cross d
  obtain ⟨l,eq⟩ := along_of_det (sub_ne_zero.mpr ne) hz
  have h : φ t - φ z = l * (φ t - φ y) := by
    rw [← neg_sub,← neg_sub (φ y),mul_neg]
    exact congrArg Neg.neg (by simpa only [map_sub,map_smul,smul_eq_mul] using congrArg φ eq)
  have h₁ := s.le z (c.openSegment_subset ma mb mz)
  have h₂ : φ y < φ z := (convex_halfSpace_gt φ.toLinearMap.isLinear (φ y)).openSegment_subset la lb mz
  apply s.both ma mb mz
  by_contra diff
  have p : 0 < l := pos_of_mul_pos_left (h ▸ sub_pos.mpr (h₁.lt_of_ne diff)) (sub_pos.mpr lt).le
  have hi : l ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
    rw [one_mul,← h]
    exact sub_le_sub le_rfl h₂.le
  have zi : z ∈ interior H := by
    rw [show z = t + l • (y-t) by rw [← eq,add_sub_cancel]]
    exact c.add_smul_mem_interior (c.openSegment_subset a b m)
      (by simpa only [add_sub_cancel] using my) ⟨p,hi⟩
  apply out
  rw [openSegment_eq_image_lineMap] at mz
  obtain ⟨q,_,e⟩ := mz
  exact (openSegment_subset_union _ _ (z := z) ⟨q,e⟩).trans
    (insert_subset_iff.mpr ⟨zi,union_subset (c.openSegment_self_interior_subset_interior ma zi)
      (c.openSegment_interior_self_subset_interior zi mb)⟩) mv

end
end Tame.Graph

end
