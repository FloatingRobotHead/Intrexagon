module

public import Intrexagon.MixedBarrier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s L R : ℝ} {D E F : Set ℝ}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def LowQuiet (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, ∀ j ∈ Ico L t, proj J K p i = proj J K p t →
    Bond J K p i j → ¬ OrdinaryFull J K p i j

theorem MixedArc.convex_frame (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (l : LowLeft J K t p) (n : ¬ OftenForward J K p L t) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Curved (proj J K t p) := by
  obtain ⟨i,⟨⟨a,_⟩,v⟩,ni⟩ := (l.and_eventually (h.on_cone s n)).and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT h.lt)) |>.exists
  obtain ⟨j,⟨b,_⟩,w⟩ := (l.and_eventually (h.weak_after n (Ioo_subset_Ico_self ni) a)).exists
  obtain ⟨d,y⟩ := w b
  obtain ⟨u,k,_,_,_,g,_,q,_,_,o⟩ := weak_order s.sel
    (angle_lower s.world.faithful s.neg a) (angle_lower s.world.faithful s.neg b) d y (Or.inl (v a))
  have lt := lower_reciprocal s.neg d b
  have o' := (o.resolve_right (fun r => lt.not_gt r.1)).2
  rw [proj_look] at o'
  refine ⟨⟨u,k,g,1,q.nz,one_ne_zero⟩,q,?_⟩
  simpa only [Axis.Curved,one_mul] using q.strict s.angle s.view.rich s.view.faithful o'

theorem MixedArc.quiet_arc (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) (n : ¬ OftenForward J K p L t) :
    ∃ L' R', MixedArc J K p L' t R' ∧ LowQuiet J K p L' t := by
  obtain ⟨F,f,c⟩ := h.convex_frame s l n
  obtain ⟨L',R',k,d⟩ := s.mixed_arc b m l r (eventually_nhdsWithin_iff.mp (h.on_cone s n))
  have on (i) (mi : i ∈ Ico L' t) (v : Bond J K p i t) : OnCone J K t C i :=
    d (k.track.left (Ico_subset_Icc_self mi)) mi.2 v
  refine ⟨L',R',k,?_⟩
  intro i mi j mj e v
  have a := (k.low _ mi e).1
  have w := (k.low _ mj (v.same.symm.trans e)).1
  have x := angle_lower s.world.faithful s.neg a
  have y := angle_lower s.world.faithful s.neg w
  exact f.comparison s.angle c s.neg x y v (Or.inl (factor_positive s.neg w.low w.lt))
    (f.on_side x (on i mi a) 1) (f.on_side y (on j mj w) (-1))

theorem Backward.off (g : Backward J K p L b t) (h : MixedArc J K p L t R)
    (q : LowQuiet J K p L t) (m : b ∈ Ioo L t) : proj J K p b ≠ proj J K p t := by
  obtain ⟨d,y,w⟩ := g
  intro e
  exact q d ⟨(m.1.trans y.1).le,y.2⟩ b (Ioo_subset_Ico_self m) (w.active.bond.same.trans e)
    w.active.bond (w.active.ordinary (h.off _ (h.track.left (Ioo_subset_Icc_self m))))

end
end Tame.Angle

end
