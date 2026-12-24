module

public import Intrexagon.RadialBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle.Radial
open Set Filter Topology Placed Chord Support
noncomputable section

variable {O A : Pt} {S H : Set Pt} {m w x y z a b : ℝ}
open Metric

theorem restrict_image (k : IsCompact S) (d : IsTotallyDisconnected S)
    {f : Pt → ℝ} (c : ContinuousOn f S) (i : InjOn f S) :
    IsTotallyDisconnected (f '' S) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp k
  have e := (c.domRestrict.isClosedEmbedding (fun x y h =>
    Subtype.ext (i x.property y.property h))).isEmbedding
  have a : range (S.domRestrict f) = f '' S := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y,y.property,rfl⟩,
      by rintro ⟨y,m,rfl⟩; exact ⟨⟨y,m⟩,rfl⟩⟩
  rw [← a,e.isTotallyDisconnected_range,totallyDisconnectedSpace_subtype_iff]
  exact d

theorem local_dust (c : Convex ℝ H) (s : S ⊆ H \ interior H)
    (k : IsCompact S) (d : IsTotallyDisconnected S)
    (m : A ∈ S) (n : A.1 ≠ O.1) (z : row O (slope O A) w ∈ interior H) :
    ∃ V ∈ 𝓝 A, IsTotallyDisconnected (slope O '' (S ∩ V)) := by
  have a : A.1 ≠ w := by
    intro e
    rw [← e,row_slope n] at z
    exact (s m).2 z
  have ct : Continuous (fun y => row O y w) := by unfold row; fun_prop
  have l : ∀ᶠ X in 𝓝 A, X.1 ≠ O.1 ∧ row O (slope O X) w ∈ interior H ∧
      (A.1 < w → X.1 < w) ∧ (w < A.1 → w < X.1) := by
    have g : ∀ᶠ X : Pt in 𝓝 A, (A.1 < w → X.1 < w) ∧ (w < A.1 → w < X.1) := by
      rcases a.lt_or_gt with h|h
      · filter_upwards [continuous_fst.continuousAt (gt_mem_nhds h)]
          with X e using ⟨fun _ => e,fun w => (h.not_gt w).elim⟩
      filter_upwards [continuous_fst.continuousAt (lt_mem_nhds h)]
        with X e using ⟨fun w => (h.not_gt w).elim,fun _ => e⟩
    exact (continuous_fst.continuousAt.eventually_ne n).and
      (((ct.continuousAt.comp (slope_ct n)).eventually
        (eventually_mem_set.mpr (isOpen_interior.mem_nhds z))).and g)
  obtain ⟨ε,h,u⟩ := nhds_basis_closedBall.mem_iff.mp l
  refine ⟨_,closedBall_mem_nhds A h,restrict_image (k.inter_right isClosed_closedBall)
    (fun _ e => d _ (e.trans inter_subset_left))
    (fun _ x => (slope_ct (u x.2).1).continuousWithinAt) ?_⟩
  intro X x Y y e
  obtain ⟨nx,q,f,g⟩ := u x.2
  obtain ⟨ny,_,i,j⟩ := u y.2
  exact same_branch c (s x.1).1 (s y.1).1 (s x.1).2 (s y.1).2 nx ny e q
    (a.lt_or_gt.imp (fun l => ⟨f l,i l⟩) (fun l => ⟨g l,j l⟩))

variable {X : Type} [TopologicalSpace X] {F : X → Pt} {V : Set X}

theorem no_shadow (c : Convex ℝ H) (h : (interior H).Nonempty)
    (s : S ⊆ H \ interior H) (k : IsCompact S) (d : IsTotallyDisconnected S)
    (o : IsOpen V) (v : V.Nonempty) (f : ContinuousOn F V) (u : MapsTo F V S)
    (sign : (∀ x ∈ V, (F x).1 < O.1) ∨ (∀ x ∈ V, O.1 < (F x).1))
    (varies : ∀ W ⊆ V, IsOpen W → W.Nonempty →
      ∃ a b, a < b ∧ Icc a b ⊆ slope O '' (F '' W)) : False := by
  have nz (x) (i : x ∈ V) : (F x).1 ≠ O.1 :=
    sign.elim (fun l => (l _ i).ne) (fun l => (l _ i).ne')
  obtain ⟨a,b,l,g⟩ := varies V Subset.rfl o v
  obtain ⟨m,am,mb⟩ := exists_between l
  obtain ⟨_,⟨x,mx,rfl⟩,rfl⟩ := g (left_mem_Icc.mpr l.le)
  obtain ⟨_,⟨y,my,rfl⟩,rfl⟩ := g (right_mem_Icc.mpr l.le)
  obtain ⟨_,⟨z,mz,rfl⟩,rfl⟩ := g ⟨am.le,mb.le⟩
  have meet : ∃ w, row O (slope O (F z)) w ∈ interior H := by
    rcases sign with neg|pos
    · apply interior_line c h (s (u my)).1 (s (u mx)).1
      · rw [error_eq (nz _ my)]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr mb) (sub_neg.mpr (neg _ my))
      rw [error_eq (nz _ mx)]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr am) (sub_neg.mpr (neg _ mx))
    apply interior_line c h (s (u mx)).1 (s (u my)).1
    · rw [error_eq (nz _ mx)]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr am) (sub_pos.mpr (pos _ mx))
    rw [error_eq (nz _ my)]
    exact mul_pos (sub_pos.mpr mb) (sub_pos.mpr (pos _ my))
  obtain ⟨w,q⟩ := meet
  obtain ⟨U,n,t⟩ := local_dust c s k d (u mz) (nz z mz) q
  obtain ⟨W,r,b,p⟩ := mem_nhds_iff.mp
    (inter_mem (o.mem_nhds mz) ((f.continuousAt (o.mem_nhds mz)) n))
  obtain ⟨i,j,e,l⟩ := varies W (r.trans inter_subset_left) b ⟨z,p⟩
  have sub : F '' W ⊆ S ∩ U := by
    rintro _ ⟨a,y,rfl⟩
    exact ⟨u (r y).1,(r y).2⟩
  exact e.ne (t _ (l.trans (image_mono sub)) isPreconnected_Icc
    (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le))

end
end Tame.Angle.Radial

end
