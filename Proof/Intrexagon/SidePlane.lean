module

public import Intrexagon.SideUnique

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set X}
    {x : X} {E : X ≃ₜ (ℝ × P)} {f : X → ℝ}

def dir (t : ℝ) := if 0 < t then (1:ℝ) else if t < 0 then -1 else 0

theorem dir_pos {t : ℝ} (h : 0 < t) : dir t = 1 := ite_eq_left h

theorem dir_neg {t : ℝ} (h : t < 0) : dir t = -1 := by simp [dir,h.not_gt,h]

theorem dir_zero : dir 0 = 0 := by simp [dir]

theorem dir_flip (t : ℝ) : dir (-t) = -dir t := by
  rcases lt_trichotomy t 0 with h|e|h
  · rw [dir_neg h,dir_pos (neg_pos.mpr h),neg_neg]
  · subst t; simp [dir_zero]
  rw [dir_pos h,dir_neg (neg_neg_of_pos h)]

theorem dir_nonneg {u : ℝ} : 0 ≤ dir u ↔ 0 ≤ u := by
  rcases lt_trichotomy u 0 with h|h|h
  · rw [dir_neg h]
    exact iff_of_false (neg_neg_of_pos zero_lt_one).not_ge h.not_ge
  · rw [h,dir_zero]
  rw [dir_pos h]
  exact iff_of_true zero_le_one h.le

theorem dir_nonpos {u : ℝ} : dir u ≤ 0 ↔ u ≤ 0 := by
  rw [← neg_nonneg,← dir_flip,dir_nonneg,neg_nonneg]

theorem dir_ne {t : ℝ} : dir t ≠ 0 ↔ t ≠ 0 := by
  rw [Ne,Ne,le_antisymm_iff,dir_nonneg,dir_nonpos,le_antisymm_iff]

def LocalPlane (S : Set X) (E : X ≃ₜ (ℝ × P)) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ S ↔ (E y).1 = 0

omit [NormedSpace ℝ P] in
theorem plane_sign (h : x ∈ S ↔ (E x).1 = 0) :
    Signed S (fun y => dir (E y).1) x := by
  constructor
  · intro m
    have a := h.mp m
    let L (t : ℝ) := E.symm (t,(E x).2)
    have c : Continuous L := E.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have e : L 0 = x := by
      unfold L
      rw [← a,Prod.mk.eta,E.symm_apply_apply]
    have t : Tendsto L (𝓝 0) (𝓝 x) := by simpa only [e] using c.tendsto 0
    refine ⟨by simp only [a,dir_zero],?_,?_⟩
    · intro n
      obtain ⟨y,p,q⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (t.eventually n)).exists
      exact q (by simp only [show E (L y) = (y,(E x).2) from E.apply_symm_apply _]; exact dir_pos p)
    intro n
    obtain ⟨y,p,q⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually (t.eventually n)).exists
    exact q (by simp only [show E (L y) = (y,(E x).2) from E.apply_symm_apply _]; exact dir_neg p)
  intro n
  rcases lt_or_gt_of_ne (mt h.mpr n) with l|l
  · refine ⟨Or.inr (dir_neg l),?_⟩
    filter_upwards [(E.continuous.fst.tendsto x).eventually (gt_mem_nhds l)] with y k
    exact (dir_neg k).trans (dir_neg l).symm
  refine ⟨Or.inl (dir_pos l),?_⟩
  filter_upwards [(E.continuous.fst.tendsto x).eventually (lt_mem_nhds l)] with y k
  exact (dir_pos k).trans (dir_pos l).symm

omit [NormedSpace ℝ P] in
theorem LocalPlane.nearby (h : LocalPlane S E x) : Nearby S (fun y => dir (E y).1) x :=
  Filter.Eventually.mono h fun _ a => plane_sign a

theorem LocalPlane.two (h : LocalPlane S E x) : Two S x := by
  intro D m
  have i : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by
    simpa using E.symm.continuous.tendsto (E x)
  obtain ⟨r,p,e⟩ := Metric.mem_nhds_iff.mp (i (inter_mem m h))
  let A := ball (E x) r
  let L := A ∩ {y | y.1 < 0}
  let R := A ∩ {y | 0 < y.1}
  have c : Convex ℝ A := convex_ball _ _
  have a : IsLinearMap ℝ (@Prod.fst ℝ P) := (LinearMap.fst ℝ ℝ P).isLinear
  have l : Convex ℝ L := c.inter (convex_halfSpace_lt a _)
  have b : Convex ℝ R := c.inter (convex_halfSpace_gt a _)
  have sub {V : Set (ℝ × P)} (k : ∀ y ∈ V, y ∈ A ∧ y.1 ≠ 0) : E.symm '' V ⊆ D \ S := by
    rintro _ ⟨z,q,rfl⟩
    obtain ⟨u,v⟩ := e (k _ q).1
    refine ⟨u,fun n => (k _ q).2 ?_⟩
    simpa only [Homeomorph.apply_symm_apply] using v.mp n
  refine ⟨_,sub (V := L) (fun _ y => ⟨y.1,ne_of_lt y.2⟩),_,
    sub (V := R) (fun _ y => ⟨y.1,ne_of_gt y.2⟩),
    l.isPreconnected.image E.symm E.symm.continuous.continuousOn,
    b.isPreconnected.image E.symm E.symm.continuous.continuousOn,?_⟩
  filter_upwards [(E.continuous.tendsto x) (ball_mem_nhds _ p),h] with y t d n
  rcases lt_or_gt_of_ne (mt d.mpr n) with j|j
  · exact .inl ⟨E y,⟨t,j⟩,E.symm_apply_apply _⟩
  exact .inr ⟨E y,⟨t,j⟩,E.symm_apply_apply _⟩

def Flat (S : Set X) (P : Type*) [NormedAddCommGroup P] :=
  ∀ x ∈ S, ∃ E : X ≃ₜ (ℝ × P), LocalPlane S E x

theorem Flat.separating (k : Flat S P) (c : IsClosed S) : Separating S := by
  refine ⟨c,?_,?_⟩
  · intro x m
    obtain ⟨E,h⟩ := k x m
    exact ⟨_,h.nearby⟩
  intro x m
  obtain ⟨E,h⟩ := k x m
  exact h.two

end
end Tame.Sides

end
