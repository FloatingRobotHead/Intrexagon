module

public import Intrexagon.SlopeParallel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {X Y : Set R3} {x y : R3} {u v z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
variable {f g : R3 → R3}

abbrev lid (a : ℝ) := {a} ×ˢ slab

theorem lid_closed (a) : IsClosed (lid a) := isClosed_singleton.prod slab_compact.isClosed

theorem flank_compact : IsCompact flank := (isCompact_closedBall (0:R3) 1).inter_right
  (isClosed_eq continuous_snd.norm continuous_const)

theorem flank_mem (k : |a| = 1) (i : z ∈ Poly.edge) : (a,z) ∈ flank :=
  ⟨box_iff.mpr ⟨abs_le.mp k.le,rim_subset_slab i⟩,edge_iff.mp i⟩

theorem faces : cube = flank ∪ lid 1 ∪ lid (-1) := by
  refine Subset.antisymm ?_ (union_subset (union_subset flank_cube ?_) ?_)
  · intro x m
    have u := cube_box m
    have n := (box_iff.mp u).2
    have h := cube_iff.mp m
    rw [Prod.norm_def,Real.norm_eq_abs] at h
    rcases max_choice |x.1| ‖x.2‖ with i|i
    · rcases (abs_eq one_pos.le).mp (i.symm.trans h) with t|t
      · exact Or.inl (Or.inr ⟨t,n⟩)
      exact Or.inr ⟨t,n⟩
    exact Or.inl (Or.inl ⟨u,i.symm.trans h⟩)
  · rintro ⟨a,z⟩ ⟨h,i⟩
    change a = 1 at h
    subst a
    exact top_mem i
  rintro ⟨a,z⟩ ⟨h,i⟩
  change a = -1 at h
  subst a
  exact bottom_mem i

theorem fit_lid (p : Disk d) (a) : Fit (d ∘ Prod.snd) (lid a) (panel d) := by
  have l : Fit (@Prod.snd ℝ Plane) (lid a) slab :=
    ⟨continuous_snd.continuousOn,fun _ h => h.2,
      (fun _ h _ j e => Prod.ext ((show _ = a from h.1).trans (Eq.symm j.1)) e),
      fun z m => ⟨(a,z),⟨rfl,m⟩,rfl⟩⟩
  exact (Fit.inclusion p.cont p.inj).comp l

theorem glue_lid (c : Fit f X Y) (w : Form X f) (p : Disk d) (o : IsClosed X)
    (j : ∀ z ∈ Poly.edge, (a,z) ∈ X) (k : ∀ z, (a,z) ∈ X → z ∈ Poly.edge)
    (e : ∀ z ∈ Poly.edge, f (a,z) = d z) (n : Disjoint Y (face d)) :
    ∃ g, Fit g (X ∪ lid a) (Y ∪ panel d) ∧ Form (X ∪ lid a) g ∧
      EqOn g f X ∧ ∀ z ∈ slab, g (a,z) = d z := by
  have u : EqOn f (d ∘ Prod.snd) (X ∩ lid a) := by
    rintro ⟨b,z⟩ ⟨i,r,h⟩
    change b = a at r
    subst b
    exact e z (k _ i)
  have t : Y ∩ panel d ⊆ f '' (X ∩ lid a) := by
    rintro y ⟨i,b⟩
    obtain ⟨z,rfl⟩ := ((Disk.split d).subset b).resolve_left (disjoint_left.mp n i)
    exact ⟨(a,rim z),⟨j _ (mem_range_self z),rfl,(rim_norm z).le⟩,e _ (mem_range_self z)⟩
  obtain ⟨g,v,h,b⟩ := c.glue (fit_lid p a) o (lid_closed a) u t
  exact ⟨g,v,(w.congr h.symm).join
    ((p.pl.comp (Writes.ident (lid a) id).snd (fun _ m => m.2)).congr b.symm),
    h,fun _ m => b ⟨rfl,m⟩⟩

theorem close_flank (c : Fit f flank Y) (w : Form flank f) (p : Disk d) (q : Disk e)
    (l : ∀ z ∈ Poly.edge, f (1,z) = d z) (r : ∀ z ∈ Poly.edge, f (-1,z) = e z)
    (n : Disjoint Y (face d)) (o : Disjoint Y (face e)) (v : Disjoint (panel d) (panel e)) :
    ∃ g, Param g (Y ∪ (panel d ∪ panel e)) ∧ EqOn g f flank ∧
      (∀ z ∈ slab, g (1,z) = d z) ∧ (∀ z ∈ slab, g (-1,z) = e z) := by
  have i : |(-1:ℝ)| = 1 := by norm_num
  obtain ⟨h,a,b,t,u⟩ := glue_lid c w p flank_compact.isClosed
    (fun _ m => flank_mem abs_one m) (fun _ m => edge_iff.mpr m.2) l n
  obtain ⟨g,s,k,y,z⟩ := glue_lid a b q (flank_compact.isClosed.union (lid_closed 1))
    (fun _ m => Or.inl (flank_mem i m))
    (fun z m => edge_iff.mpr (m.resolve_right (fun j => by
      have : (-1:ℝ) = 1 := j.1; norm_num at this)).2)
    (fun _ m => (t (flank_mem i m)).trans (r _ m))
    (disjoint_union_left.mpr ⟨o,v.mono_right (face_sub _)⟩)
  rw [← faces,union_assoc] at s
  rw [← faces] at k
  exact ⟨g,⟨s.cont,s.inj,k,s.image⟩,(y.mono subset_union_left).trans t,
    fun z m => (y (Or.inr (show (1,z) ∈ lid 1 from ⟨rfl,m⟩))).trans (u _ m),z⟩

end
end Tame.Subdivision

end
