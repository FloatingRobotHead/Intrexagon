module

public import Intrexagon.CutRaise

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T D : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

def strip (r : ℝ) := {z : Plane | r < ‖z‖ ∧ ‖z‖ < 1}
variable {r : ℝ}

theorem strip_connected (h : 0 ≤ r) : IsPreconnected (strip r) := by
  let f (p : ℝ × WeakSakuma.T) := p.1 • rim p.2
  have c : Continuous f := continuous_fst.smul (rim_cont.comp continuous_snd)
  have t : strip r = f '' (Ioo r 1 ×ˢ univ) := by
    apply Subset.antisymm
    · rintro x ⟨a,b⟩
      have n : 0 < ‖x‖ := h.trans_lt a
      refine ⟨(‖x‖,angle x n),⟨⟨a,b⟩,mem_univ _⟩,?_⟩
      exact (congrArg (fun z => ‖x‖ • z) (rim_angle _ n)).trans (smul_inv_smul₀ n.ne' x)
    rintro _ ⟨⟨s,y⟩,⟨⟨i,j⟩,_⟩,rfl⟩
    change r < ‖s • rim y‖ ∧ ‖s • rim y‖ < 1
    rw [norm_smul_of_nonneg (h.trans i.le),rim_norm,mul_one]
    exact ⟨i,j⟩
  rw [t]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ c.continuousOn

theorem strip_slab (r : ℝ) : strip r ⊆ slab := fun _ h => h.2.le

theorem strip_inside (r : ℝ) : strip r ⊆ inner := fun _ h => inner_iff.mpr h.2

theorem compact_core (p : Disk d) (q : IsClosed D) (s : D ⊆ d '' inner) :
    ∃ r ∈ Ico (0:ℝ) 1, D ⊆ d '' closedBall 0 r ∧ Disjoint (d '' strip r) D := by
  let M := slab ∩ d ⁻¹' D
  have a : IsCompact M := slab_compact.of_isClosed_subset
    (p.cont.preimage_isClosed_of_isClosed slab_compact.isClosed q) inter_subset_left
  have b : M ⊆ inner := by
    rintro x ⟨v,g⟩
    obtain ⟨y,k,e⟩ := s g
    exact (p.inj (inner_slab k) v e) ▸ k
  have t : ∃ r ∈ Ico (0:ℝ) 1, ∀ x ∈ M, ‖x‖ ≤ r := by
    rcases M.eq_empty_or_nonempty with h|h
    · rw [h]
      exact ⟨0,⟨le_rfl,one_pos⟩,by simp⟩
    obtain ⟨x,h,m⟩ := a.exists_isMaxOn h continuous_norm.continuousOn
    exact ⟨_,⟨norm_nonneg x,inner_iff.mp (b h)⟩,fun _ i => m i⟩
  obtain ⟨r,m,h⟩ := t
  refine ⟨r,m,?_,disjoint_left.mpr ?_⟩
  · intro x j
    obtain ⟨z,v,rfl⟩ := s j
    exact ⟨z,by rw [mem_closedBall,dist_zero_right]; exact h z ⟨inner_slab v,j⟩,rfl⟩
  rintro _ ⟨z,l,rfl⟩ w
  exact l.1.not_ge (h z ⟨(strip_slab r) l,w⟩)

theorem sign_exists (p : Round S) (c : IsPreconnected D) (m : Disjoint D S) :
    ∃ f, (∀ x, Signed S f x) ∧ ∀ x ∈ D, 0 < f x := by
  obtain ⟨f,h⟩ := (p.flat.separating p.compact.isClosed).global
  rcases D.eq_empty_or_nonempty with e|⟨x,l⟩
  · exact ⟨f,h,by simp [e]⟩
  have u (y) (k : y ∈ D) : f y = f x :=
    Signed.constant c (fun _ a => ⟨mem_univ _,disjoint_left.mp m a⟩) (fun z _ => h z) k l
  rcases ((h x).2 (disjoint_left.mp m l)).1 with a|a
  · exact ⟨f,h,fun y k => by rw [u _ k,a]; exact one_pos⟩
  exact ⟨-f,fun z => (h z).neg,fun y k => by rw [Pi.neg_apply,u _ k,a,neg_neg]; exact one_pos⟩

theorem side_band (p : Round S) (q : Pair d a) (s : IsClosed (S ∩ a '' inner)) :
    ∃ D f, IsClosed D ∧ Disjoint (d '' slab) D ∧ S ∩ a '' inner ⊆ D ∧
      (∀ x, Signed S f x) ∧ ∀ y ∈ a '' inner, y ∉ D → 0 < f y := by
  obtain ⟨r,h,i,m⟩ := compact_core q.b s inter_subset_right
  have n : Disjoint (a '' strip r) S := by
    apply disjoint_left.mpr
    intro y b t
    exact disjoint_left.mp m b ⟨t,image_mono (strip_inside _) b⟩
  obtain ⟨f,u,w⟩ := sign_exists p ((strip_connected h.1).image _
    (q.b.cont.mono (strip_slab r))) n
  have t : closedBall (0:Plane) r ⊆ inner := fun z e =>
    inner_iff.mpr (by rw [mem_closedBall,dist_zero_right] at e; exact e.trans_lt h.2)
  refine ⟨_,f,((isCompact_closedBall _ _).image_of_continuousOn
    (q.b.cont.mono (t.trans inner_slab))).isClosed,q.symm.miss.symm.mono_right (image_mono t),
      i,u,?_⟩
  rintro _ ⟨x,k,rfl⟩ e
  apply w
  refine ⟨x,⟨?_,inner_iff.mp k⟩,rfl⟩
  exact lt_of_not_ge fun b => e ⟨x,by rw [mem_closedBall,dist_zero_right]; exact b,rfl⟩

end
end Tame.Cut

end
