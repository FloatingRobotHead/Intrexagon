module

public import Intrexagon.MatchAxis
public import Intrexagon.SeamLoop

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u t l r : ℝ} {A B I O : Set Sphere}
  {e f : Plane → R3} {w k : R3 → Sphere} {h j : Sphere → Sphere} {x : R3}
open Tame.Cut
attribute [local instance] Double.metric
variable {F : Set Sphere}
variable {h₁ h₂ : Sphere → Sphere}

theorem full_turn (p : Cell K H S I O a b) :
    arc K a b ∪ arc K b (a+1) = Turn.track K := by
  rw [arc,arc,← image_union,Icc_union_Icc_eq_Icc p.lt.le p.short.le]
  apply Subset.antisymm
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨_,⟨t,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨n,m,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ) < 1) x a
  exact ⟨_,Ico_subset_Icc_self m,(show Periodic (onK K) 1 from period K).sub_zsmul_eq n⟩

theorem start_frames (p : Cell K H S I O a b) (c : ∀ t, View.BoxAt K t) :
    ∃ h, Frame K H S I O a b firstModel h ∧ Frame K H S O I b (a+1) lastModel h ∧
      Fit h (closure I ∪ closure O) (firstModel '' box ∪ lastModel '' box) := by
  obtain ⟨_,_,_,_,_,_,_,_,w,d⟩ := divide p c
  have z := d.aligned
  let f := firstModel ∘ invFunOn w box
  have t : Fit f (closure I) (firstModel '' box) := first_model.comp (z.full.inverse box_compact)
  have q : Frame K H S I O a b firstModel f :=
    per_cell (α := id) p t z.full (fun _ i => congrArg firstModel (z.full.left i))
      first_model continuous_id injective_id (mapsTo_id _) z.full z.border z.start z.finish
  obtain ⟨j,s,n⟩ := fill_ball p.swap last_model (h := f) (by rw [models_seam]; exact q.border)
  obtain ⟨h,A,k,o⟩ := t.glue s isClosed_closure isClosed_closure
    (by rw [p.split.inter]; exact n.symm)
    (by rw [p.split.inter,models_meet,q.border.image])
  have m := q.congr k.symm
  exact ⟨h,m,⟨p.swap,last_model,s.congr o.symm,by rw [models_seam]; exact m.border,
    m.right.trans last_end.symm,by rw [period,m.left,first_end]⟩,A⟩

theorem shrink_seam (K : Knot) (no : ¬ Minor.HasCertificate K) (c : ∀ t, View.BoxAt K t) :
    ∃ H B, Cells.Shrinking (Turn.track K) Double.circle H B ∧
      ∃ (S : Set Space) (p : Space) (F : Space ≃ₜ Space),
        p ∈ S ∧ PreservesRound F ∧
        (∀ᶠ x in 𝓝 p, x ∈ S ↔ F x 0 = 0) ∧
        ∀ n, H n p = firstModel (ax 1) ∧ MapsTo (H n) (surface S) (firstModel '' cube) := by
  obtain ⟨G,a,b,T,m,z,u,v⟩ := View.initial_plane c
  obtain ⟨I,O,p⟩ := Subdivision.cell m z.links z.lt z.short
  obtain ⟨h,q,r,F⟩ := start_frames p c
  have w := (Assembly.active q).join (Assembly.active r) F
    (by rw [p.split.inter,inter_self]) subset_union_left
  rw [p.split.full,models_cover,models_marked,full_turn p] at w
  let s : Stage K (Turn.track K) Double.circle (surface (View.skin G)) := ⟨h,_,w⟩
  obtain ⟨H,B,t,e⟩ := s.sequence c no
  refine ⟨H,B,t,_,K.curve b,T,View.Links.last z.links,u,v,fun n =>
    ⟨(e n p.last).trans q.right,?_⟩⟩
  exact fun x i => (e n i).symm ▸ q.border.maps i

theorem shrinking (K : Knot) (no : ¬ HasTrefoilHexagon K) (c : ∀ t, View.BoxAt K t) :
    ∃ H B, Cells.Shrinking (Turn.track K) Double.circle H B := by
  obtain ⟨H,B,s,_⟩ := shrink_seam K (fun h => no h.inscribed) c
  exact ⟨H,B,s⟩

end
end Tame.Matching

end
