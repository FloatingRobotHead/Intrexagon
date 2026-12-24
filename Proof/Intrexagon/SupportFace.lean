module

public import Intrexagon.WeakVision
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

structure SupportsAt (H : Set Pt) (t : Pt) (φ : Pt →L[ℝ] ℝ) : Prop where
  le : ∀ z ∈ H, φ z ≤ φ t
  lt : ∀ z ∈ interior H, φ z < φ t

theorem supports_at (c : Convex ℝ H) (n : (interior H).Nonempty) (m : t ∉ interior H) :
    ∃ φ, SupportsAt H t φ := by
  obtain ⟨φ,b⟩ := geometric_hahn_banach_open_point c.interior isOpen_interior m
  refine ⟨φ,?_,b⟩
  have sub : closure (interior H) ⊆ {z | φ z ≤ φ t} :=
    closure_minimal (fun z h => (b z h).le) (isClosed_le φ.continuous continuous_const)
  rw [c.closure_interior_eq_closure_of_nonempty_interior n] at sub
  exact fun z h => sub (subset_closure h)

theorem SupportsAt.both {u : Pt} (s : SupportsAt H t φ) (a : A ∈ H) (b : B ∈ H)
    (m : u ∈ openSegment ℝ A B) (e : φ u = φ t) : φ A = φ t ∧ φ B = φ t := by
  have h : φ t ∈ openSegment ℝ (φ A) (φ B) := by
    change φ t ∈ openSegment ℝ (φ.toLinearMap.toAffineMap A) (φ.toLinearMap.toAffineMap B)
    rw [← image_openSegment]
    exact ⟨_,m,e⟩
  by_cases same : φ A = φ B
  · rw [← same,openSegment_same,mem_singleton_iff] at h
    exact ⟨h.symm,same.symm.trans h.symm⟩
  rw [openSegment_eq_Ioo' same] at h
  exact (h.2.not_ge (max_le (s.le A a) (s.le B b))).elim

theorem det_segment (V t A B : Pt) :
    (fun Z => det V (Z-t)) '' openSegment ℝ A B =
      openSegment ℝ (det V (A-t)) (det V (B-t)) := by
  let L := (form V.2 (-V.1)).toAffineMap
  let F := AffineMap.const ℝ Pt (L t) - L
  have e (P : Pt) : det V (P-t) = F P := by
    rw [det_turn,det_form,map_sub,neg_sub]; rfl
  simp only [e]
  exact image_openSegment ℝ F A B

theorem along_of_det {v w : Pt} (n : v ≠ 0) (z : det v w = 0) : ∃ l : ℝ, w = l • v := by
  obtain ⟨p,hp⟩ : ∃ p, det v p ≠ 0 := by
    by_contra! h
    exact n (Prod.ext (by simpa [det] using h (0,1)) (by simpa [det] using h (1,0)))
  have k := expand_det v w p
  rw [z,zero_smul,add_zero] at k
  exact ⟨det w p / det v p,by rw [div_eq_inv_mul,← smul_smul,k,inv_smul_smul₀ hp]⟩

theorem SupportsAt.cross (s : SupportsAt H t φ) (a : A ∈ H) (b : B ∈ H)
    (m : t ∈ openSegment ℝ A B) (ab : A ≠ B) (my : y ∈ interior H) :
    det (y-t) (A-t) * det (y-t) (B-t) < 0 := by
  have ne : y ≠ t := fun e => (s.lt y my).ne (congrArg φ e)
  have l := s.both a b m rfl
  have no {z : Pt} (hz : φ z = φ t) (d : det (y-t) (z-t) = 0) : z = t := by
    obtain ⟨r,eq⟩ := along_of_det (sub_ne_zero.mpr ne) d
    have v := congrArg φ eq
    simp only [map_sub,hz,sub_self,map_smul,smul_eq_mul] at v
    have z0 := (mul_eq_zero.mp v.symm).resolve_right (sub_ne_zero.mpr (s.lt y my).ne)
    apply sub_eq_zero.mp
    rw [eq,z0,zero_smul]
  have z : (0:ℝ) ∈ openSegment ℝ (det (y-t) (A-t)) (det (y-t) (B-t)) := by
    rw [← det_segment]
    exact ⟨_,m,by simp [det]⟩
  rcases lt_trichotomy (det (y-t) (A-t)) (det (y-t) (B-t)) with h|h|h
  · rw [openSegment_eq_Ioo h] at z
    exact mul_neg_of_neg_of_pos z.1 z.2
  · rw [← h,openSegment_same,mem_singleton_iff] at z
    exact (ab ((no l.1 z.symm).trans (no l.2 (h.symm.trans z.symm)).symm)).elim
  rw [openSegment_symm,openSegment_eq_Ioo h] at z
  exact mul_neg_of_pos_of_neg z.2 z.1

end
end Tame.Graph

end
