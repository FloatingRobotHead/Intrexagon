module

public import Intrexagon.MixedHull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w s L R : ℝ} {D : Set ℝ} {B : Pt}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def LowLeft (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Force J K p i t
def LowRight (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[>] t, Force J K p i t

theorem LowRight.back (h : LowRight J K t p) : LowLeft J K.back (backwards t) (-p) :=
  (back_nhds t).1.frequently (h.mono fun _ v => ⟨v.1.back,ordinary_back v.2⟩)

theorem Scene.mixed_down (s : Scene J K t D C p) (m : ¬ Higher J K t p)
    (b : Bond J K p i t) : Force J K p i t :=
  ⟨b,by_contra fun w => m (weak_central s.sel (angle_lower s.world.faithful s.neg b)
    (Or.inr ⟨b,w⟩)).1⟩

theorem Scene.mixed_up (s : Scene J K t D C p) (m : ¬ Higher J K t p)
    (b : Bond J K p t i) : Force J K p t i :=
  ⟨b,by_contra fun w => m (weak_central s.sel (angle_higher s.world.faithful s.neg b)
    (Or.inl ⟨b,w⟩)).1⟩

theorem either_side {P : ℝ → Prop} (h : ∃ᶠ i in 𝓝 t, P i) (e : ¬ P t) :
    (∃ᶠ i in 𝓝[<] t, P i) ∨ (∃ᶠ i in 𝓝[>] t, P i) := by
  by_contra! w
  obtain ⟨i,a,b,c⟩ := (h.and_eventually ((eventually_nhdsWithin_iff.mp w.1).and
    (eventually_nhdsWithin_iff.mp w.2))).exists
  rcases lt_trichotomy i t with l|rfl|l
  · exact b l a
  · exact e a
  exact c l a

theorem Scene.mixed_types (s : Scene J K t D C p) (m : ¬ Higher J K t p) :
    (LowLeft J K t p ∨ LowRight J K t p) ∧ (FullLeft J K t p ∨ FullRight J K t p) := by
  have f := faces.mpr s.neg
  have v : ∀ᶠ i in 𝓝 t, front J K p i := (f.near tendsto_const_nhds tendsto_id).1
  constructor
  · apply either_side (P:=fun i => Force J K p i t) _ (fun u => lt_irrefl _ u.1.lt)
    intro e
    apply m
    filter_upwards [v,e] with i fi no a
    rcases lt_or_gt_of_ne a.1 with n|n
    · exact n
    have l : alt J K p i < alt J K p t := by
      apply (inv_lt_inv₀ fi f).mpr
      rw [depth_change J K t,depth_change J K t,depth_self]
      exact sub_lt_sub_right n _
    exact (no (s.mixed_down m ⟨fi,f,(a.central s.neg fi).2,l⟩)).elim
  apply either_side (P:=fun i => Force J K p t i) _ (fun u => lt_irrefl _ u.1.lt)
  apply (s.sel.same.and_eventually v).mono
  rintro i ⟨⟨l,e⟩,fi⟩
  have b : SameAngle J K t p i := ⟨l.ne,e⟩
  exact s.mixed_up m ⟨f,fi,(b.central s.neg fi).2.symm,(factor_above s.neg fi).mpr l⟩

theorem Scene.one_left (s : Scene J K t D C p) (l : LowLeft J K t p) (u : FullLeft J K t p) :
    False := by
  obtain ⟨L,R,h,_⟩ := s.around univ_mem
  obtain ⟨x,⟨lx,xt⟩,a⟩ := frequently_iff.mp l (Ioo_mem_nhdsLT h.lt)
  obtain ⟨v,w,⟨vt,tw⟩,m⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((alt_ct a.1.high).eventually (lt_mem_nhds a.1.lt))
  obtain ⟨b,⟨g,bt⟩,q⟩ := frequently_iff.mp u (Ioo_mem_nhdsLT (max_lt xt vt))
  obtain ⟨xb,vb⟩ := max_lt_iff.mp g
  obtain ⟨i,mi,c⟩ := frequently_iff.mp l (Ioo_mem_nhdsLT bt)
  obtain ⟨j,mj,d⟩ := frequently_iff.mp u (Ioo_mem_nhdsLT bt)
  have n := h.off b ⟨(lx.trans xb).le,bt.le.trans h.tr.le⟩
  have guard := h.protect_left h.core (lx.trans xb).le bt le_rfl h.tr.le (q.B n) n
  apply guard b t bt Subset.rfl x ⟨lx.le,xb⟩ (fun y hy => m ⟨vb.trans_le hy.1,hy.2.trans_lt tw⟩)
  rw [a.1.same]
  exact s.two_sides c.1 d.1 (convex_convexHull ℝ _)
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mi)).mono fun _ e =>
      in_body _ _ _ (Ioo_subset_Icc_self e))
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mj)).mono fun _ e =>
      in_body _ _ _ (Ioo_subset_Icc_self e))

end
end Tame.Angle

end
