module

public import Intrexagon.AngularSlopes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D F V W : Set ℝ}
  {C H : Set Pt}
open Graph
variable {q : D} {S : Set Pt}

theorem proj_ct (d : J.L (ray K p i) ≠ 0) : ContinuousAt (proj J K p) i :=
  angle_ct d

theorem Viewing.no_shadow (v : Viewing J K t D C) (pD : p ∈ D)
    (c : Convex ℝ H) (h : (interior H).Nonempty)
    (s : S ⊆ H \ interior H) (k : IsCompact S) (d : IsTotallyDisconnected S)
    (all : ∀ᶠ x : D in 𝓝 q, J.L (ray K p x) ≠ 0 ∧ proj J K p x ∈ S) : False := by
  let O := proj J K t p
  let F : D → Pt := fun i => proj J K p i
  obtain ⟨V,b,o,m⟩ := mem_nhds_iff.mp all
  have ct (i : D) (a : i ∈ V) : ContinuousAt F i :=
    (proj_ct (b a).1).comp continuous_subtype_val.continuousAt
  obtain ⟨U,y,l,r⟩ := v.cover.open_part o ⟨q,m⟩
  obtain ⟨P,w,_,hP⟩ := v.rich.part y l
  obtain ⟨X,mx,off⟩ := hP.vary v.faithful 0 1 O.1
  obtain ⟨A,g,rfl⟩ := w mx
  obtain ⟨i,a,rfl⟩ := r g
  have n : (F i).1 ≠ O.1 := (read_slope (v.neg p pD) (v.neg i i.property) (b a).1).1.mpr
    (by simpa [MinimalCover.map,shear] using off)
  have side : ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧
      ((∀ x ∈ W, (F x).1 < O.1) ∨ (∀ x ∈ W, O.1 < (F x).1)) := by
    rcases n.lt_or_gt with l|l
    · obtain ⟨W,j,t,w⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds a)
        ((ct i a).fst (gt_mem_nhds l)))
      exact ⟨W,j.trans inter_subset_left,t,⟨i,w⟩,Or.inl (fun _ g => (j g).2)⟩
    obtain ⟨W,j,t,w⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds a)
      ((ct i a).fst (lt_mem_nhds l)))
    exact ⟨W,j.trans inter_subset_left,t,⟨i,w⟩,Or.inr (fun _ g => (j g).2)⟩
  obtain ⟨W,r,g,y,sign⟩ := side
  refine Radial.no_shadow c h s k d g y (fun j l => (ct _ (r l)).continuousWithinAt)
    (fun _ l => (b (r l)).2) sign ?_
  intro Y z t' w
  have a (x : D) (m : x ∈ Y) :=
    read_slope (v.neg p pD) (v.neg x x.property) (b (r (z m))).1
  obtain ⟨i,j,l,ss⟩ := v.slope_changes t' w (O := O) fun x m =>
    (a x m).1.mp (sign.elim (fun j => (j x (z m)).ne) (fun j => (j x (z m)).ne'))
  refine ⟨i,j,l,ss.trans ?_⟩
  rintro _ ⟨_,⟨x,mm,rfl⟩,rfl⟩
  exact ⟨F x,mem_image_of_mem _ mm,(a x mm).2⟩

end
end Tame.Angle

end
