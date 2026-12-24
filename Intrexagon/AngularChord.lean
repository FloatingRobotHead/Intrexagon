module

public import Intrexagon.AngularGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b c d j k x y z u v w r s : ℝ} {I : Set ℝ}
variable {g f : ℝ → ℝ} {M : ℝ}

open AffineMap

def Inside (I : Set ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, x < y → f x ≤ 0 → f y ≤ 0 → ∃ z ∈ Ioo x y, f z ≤ 0

def Rise (I : Set ℝ) (f : ℝ → ℝ) (M : ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, x < y → f y < f x →
    ∃ z ∈ Icc (lineMap x y (-M)) x, f x < f z

theorem Inside.nonpos (d : Inside I f) (h : Continuous f) (u : Icc a b ⊆ I)
    (hx : x ∈ Ioo a b) (l : f a ≤ 0) (r : f b ≤ 0) : f x ≤ 0 := by
  by_contra! p
  have k := isClosed_le h (continuous_const (y := (0:ℝ)))
  obtain ⟨y,⟨m,e⟩,s⟩ := (isCompact_Icc.inter_right k).exists_isMaxOn
    ⟨_,left_mem_Icc.mpr hx.1.le,l⟩ continuous_id.continuousOn
  obtain ⟨z,⟨n,g⟩,t⟩ := (isCompact_Icc.inter_right k).exists_isMinOn
    ⟨_,right_mem_Icc.mpr hx.2.le,r⟩ continuous_id.continuousOn
  have yx := m.2.lt_of_ne (show y ≠ x from fun e' => p.not_ge (e' ▸ e))
  have xz := n.1.lt_of_ne (show x ≠ z from fun e' => p.not_ge (e'.symm ▸ g))
  obtain ⟨w,⟨j,v⟩,o⟩ := d y (u ⟨m.1,(yx.trans hx.2).le⟩)
    z (u ⟨(hx.1.trans xz).le,n.2⟩) (yx.trans xz) e g
  rcases le_total w x with q|q
  · exact j.not_ge (s (show w ∈ _ from ⟨⟨m.1.trans j.le,q⟩,o⟩))
  exact v.not_ge (t (show w ∈ _ from ⟨⟨q,v.le.trans n.2⟩,o⟩))

theorem Rise.nonpos (d : Rise I f M) (h : Continuous f) (u : Icc a b ⊆ I)
    (hx : x ∈ Ioo a b) (l : f a ≤ 0) (r : f b ≤ 0) : f x ≤ 0 := by
  by_contra! p
  obtain ⟨y,m,s⟩ := isCompact_Icc.exists_isMaxOn
    ⟨x,Ioo_subset_Icc_self hx⟩ h.continuousOn
  obtain ⟨z,⟨n,e⟩,t⟩ := (isCompact_Icc.inter_right (isClosed_eq h
    (continuous_const (y := f y)))).exists_isMaxOn ⟨y,m,rfl⟩ continuous_id.continuousOn
  change f z = f y at e
  have k : 0 < f z := e.symm ▸ p.trans_le (s (Ioo_subset_Icc_self hx))
  have az := n.1.lt_of_ne (fun f => k.not_ge (f ▸ l))
  have zb := n.2.lt_of_ne (fun f => k.not_ge (f.symm ▸ r))
  have g : ∀ᶠ w in 𝓝 z, a < lineMap z w (-M) :=
    (show Continuous (fun w => lineMap z w (-M)) by
      simp only [lineMap_apply_ring]; fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using az))
  obtain ⟨w,⟨q,v⟩,j⟩ := ((g.and (gt_mem_nhds zb)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi z)) |>.and self_mem_nhdsWithin).exists
  change z < w at j
  change w < b at v
  have mw : w ∈ Icc a b := ⟨(az.trans j).le,v.le⟩
  have ow : f w < f z := ((s mw).trans e.ge).lt_of_ne fun ew =>
    j.not_ge (t (show w ∈ _ from ⟨mw,ew.trans e⟩))
  obtain ⟨b',m',r'⟩ := d z (u n) w (u mw) j ow
  exact r'.not_ge ((s (show b' ∈ Icc a b from ⟨q.le.trans m'.1,m'.2.trans n.2⟩)).trans e.ge)

end
end Tame.Angle

end
