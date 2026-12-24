module

public import Tame.KnotRay
public import Tame.Continuation
public import Tame.Displacement
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Knot
open Set
noncomputable section

variable (K : Knot) {H : Set Space}

def activeTimes (H : Set Space) : Set ℝ := frontier (K.curve ⁻¹' H)

def activeImage (H : Set Space) : Set Space := K.curve '' K.activeTimes H

theorem activeTimes_eq (hH : IsClosed H) :
    K.activeTimes H = (K.curve ⁻¹' H) \ interior (K.curve ⁻¹' H) :=
  (hH.preimage K.continuous).frontier_eq

theorem activeTimes_interior (hH : IsClosed H) :
    interior (K.activeTimes H) = ∅ :=
  interior_frontier (hH.preimage K.continuous)

theorem activeTimes_totallyDisconnected (hH : IsClosed H) :
    IsTotallyDisconnected (K.activeTimes H) := by
  rw [isTotallyDisconnected_iff_lt]
  intro x _ y _ hxy
  by_contra! h
  have sub : Ioo x y ⊆ K.activeTimes H := by
    intro z hz
    by_contra hn
    exact h z hn hz
  have h' := (Set.nonempty_Ioo.mpr hxy).mono (interior_maximal sub isOpen_Ioo)
  rw [K.activeTimes_interior hH] at h'
  exact Set.not_nonempty_empty h'

theorem activeImage_subset (hH : IsClosed H) : K.activeImage H ⊆ H := by
  rw [activeImage, K.activeTimes_eq hH]
  exact image_subset_iff.mpr diff_subset

theorem curve_mem_activeImage_iff (H : Set Space) (t : ℝ) :
    K.curve t ∈ K.activeImage H ↔ t ∈ K.activeTimes H := by
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨s,hs,he⟩
  simp only [activeTimes,frontier_eq_closure_inter_closure,mem_inter_iff,
    mem_closure_iff_frequently] at hs ⊢
  exact ⟨Ray.transfer_often (R := fun v => v ∈ H) he hs.1,
    Ray.transfer_often (R := fun v => v ∉ H) he hs.2⟩

theorem curve_mem_activeImage_zero_iff {h : Space → ℝ} {t : ℝ} (hz : h (K.curve t) = 0) :
    K.curve t ∈ K.activeImage {x | h x = 0} ↔
      Displacement.upAt (h ∘ K.curve) t ∨ Displacement.downAt (h ∘ K.curve) t := by
  have eq : (K.curve ⁻¹' {x | h x = 0})ᶜ =
      {s | 0 < h (K.curve s)} ∪ {s | h (K.curve s) < 0} := by
    ext s
    exact ne_iff_lt_or_gt.trans or_comm
  rw [K.curve_mem_activeImage_iff, activeTimes, frontier_eq_closure_inter_closure, eq,
    closure_union, mem_inter_iff, and_iff_right (subset_closure (show t ∈
      K.curve ⁻¹' {x | h x = 0} from hz))]
  rfl

theorem activeImage_interval (H : Set Space) (a : ℝ) :
    K.activeImage H = K.curve '' (Icc a (a+1) ∩ K.activeTimes H) := by
  have eq : K.curve ⁻¹' K.activeImage H = K.activeTimes H :=
    Set.ext fun t => K.curve_mem_activeImage_iff H t
  rw [← eq]
  exact (Ray.turn_image K (image_subset_range _ _) a).symm

theorem activeImage_compact (H : Set Space) : IsCompact (K.activeImage H) := by
  rw [K.activeImage_interval H 0]
  exact (isCompact_Icc.inter_right isClosed_frontier).image K.continuous

theorem activeImage_totallyDisconnected (hH : IsClosed H) :
    IsTotallyDisconnected (K.activeImage H) := by
  obtain ⟨a,ha⟩ : ∃ a, a ∉ K.activeTimes H := by
    by_contra! all
    have eq : K.activeTimes H = univ := eq_univ_of_forall all
    have h := K.activeTimes_interior hH
    rw [eq, interior_univ] at h
    exact Set.univ_nonempty.ne_empty h
  let S := Icc a (a+1) ∩ K.activeTimes H
  have emb := Ray.turn_embedding K (show IsClosed (K.activeTimes H) from isClosed_frontier) ha
  have ran : range (fun x : S => K.curve x) = K.curve '' S := range_domRestrict _ _
  rw [K.activeImage_interval H a, ← ran, emb.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact fun u hu => K.activeTimes_totallyDisconnected hH u (hu.trans inter_subset_right)

end
end Tame.Knot

end
