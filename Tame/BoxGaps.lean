module

public import Tame.BoxRay
public import Tame.BoxSeparator
public import Tame.SplitLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Metric
noncomputable section

abbrev FrameBase (τ : ℝ) := Base τ × (Bool → Time)
variable (K : Knot) {τ δ : ℝ}

def start (p : FrameBase τ) (i : Bool) : ℝ :=
  if i then p.1.1.val + p.1.2.val else p.1.1.val

def gap (δ : ℝ) (p : FrameBase τ) (i : Bool) : ℝ :=
  δ + (1-2*δ)*(p.2 i).val

theorem start_continuous (i : Bool) : Continuous (fun p : FrameBase τ => start p i) := by
  cases i
  · exact continuous_fst.fst.subtype_val
  · exact continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val

theorem gap_continuous (δ : ℝ) (i : Bool) : Continuous (fun p : FrameBase τ => gap δ p i) :=
  continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_snd).subtype_val)

theorem start_mem (ht : 0 < τ) (p : FrameBase τ) (i : Bool) : start p i ∈ Icc (0:ℝ) 2 := by
  cases i <;> simp only [start,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith [p.1.1.property.1,p.1.1.property.2,p.1.2.property.1,p.1.2.property.2]

theorem gap_mem (hs : δ < 1/2) (p : FrameBase τ) (i : Bool) :
    gap δ p i ∈ Icc δ (1-δ) := by
  have width : 0 ≤ 1-2*δ := by linarith
  exact ⟨le_add_of_nonneg_right (mul_nonneg width (p.2 i).property.1),
    by unfold gap; linarith [mul_le_of_le_one_right width (p.2 i).property.2]⟩

theorem start_seam (d : Icc τ (1-τ)) (u : Bool → Time) (i : Bool) :
    start (topEdge d,u) i = start (bottom d,u) i + 1 := by
  cases i <;> simp [start,topEdge,bottom,add_comm]

def chord (δ : ℝ) (p : FrameBase τ) :=
  K.curve (start p true + gap δ p true) - K.curve (start p true)

theorem chord_continuous (δ : ℝ) : Continuous (chord K (τ := τ) δ) :=
  (K.continuous.comp ((start_continuous true).add (gap_continuous δ true))).sub
    (K.continuous.comp (start_continuous true))

theorem chord_ne (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) : chord K δ p ≠ 0 := by
  have h := gap_mem hs p true
  exact sub_ne_zero.mpr (knot_distinct K
    (show start p true < start p true + gap δ p true by linarith [h.1])
    (by linarith [h.2])).symm

def unitChord (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) : sphere (0 : Space) 1 :=
  ⟨‖chord K δ p‖⁻¹ • chord K δ p,by
    rw [mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (chord_ne K hd hs p))]⟩

theorem unitChord_continuous (hd : 0 < δ) (hs : δ < 1/2) :
    Continuous (unitChord K (τ := τ) hd hs) :=
  (((chord_continuous K δ).norm.inv₀ (fun p => norm_ne_zero_iff.mpr (chord_ne K hd hs p))).smul
    (chord_continuous K δ)).subtype_mk _

def wz (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) : LineParam :=
  (wrap (start p true),unitChord K hd hs p)

theorem wz_line (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) :
    through K (wz K hd hs p) = axisLine (K.curve (start p true)) (chord K δ p) := by
  change axisLine (K.curve (Int.fract (start p true))) (‖chord K δ p‖⁻¹ • chord K δ p) = _
  rw [knot_fract]
  unfold axisLine
  rw [Submodule.span_singleton_smul_eq (inv_ne_zero
    (norm_ne_zero_iff.mpr (chord_ne K hd hs p))).isUnit]

theorem wz_seam (hd : 0 < δ) (hs : δ < 1/2) (d : Icc τ (1-τ)) (u : Bool → Time) :
    wz K hd hs (topEdge d,u) = wz K hd hs (bottom d,u) := by
  have e : chord K δ (topEdge d,u) = chord K δ (bottom d,u) := by
    unfold chord
    rw [start_seam,add_right_comm _ (1 : ℝ),K.periodic,K.periodic]
    rfl
  apply Prod.ext
  · change wrap (start (topEdge d,u) true) = wrap (start (bottom d,u) true)
    rw [start_seam]
    simpa only [Int.cast_one] using wrap_add (start (bottom d,u) true) 1
  · exact Subtype.ext (congrArg (fun z : Space => ‖z‖⁻¹ • z) e)

theorem wz_coordinate_continuous (hd : 0 < δ) (hs : δ < 1/2)
    {t : FrameBase τ → ℝ} (ct : Continuous t) :
    Continuous (fun p => lineCoordinate K.curve (through K (wz K hd hs p)) (t p)) := by
  apply continuous_wrap (g := fun q : FrameBase τ × Time =>
    lineCoordinate K.curve (through K (q.2,unitChord K hd hs q.1)) (t q.1)) (start_continuous true)
  · let m (q : FrameBase τ × Time) : LineParam × ℝ :=
      ((q.2,unitChord K hd hs q.1),t q.1)
    have cm : Continuous m :=
      (continuous_snd.prodMk ((unitChord_continuous K hd hs).comp continuous_fst)).prodMk
        (ct.comp continuous_fst)
    have H := (line_normalization K).comp cm
    exact H
  · intro p
    have e : K.curve 0 = K.curve 1 := by simpa using (K.periodic 0).symm
    simp [through,e]

def growth (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) (i : Bool) :=
  increase K (wz K hd hs p) (start p i) (gap δ p i)

theorem growth_continuous (hd : 0 < δ) (hs : δ < 1/2) (i : Bool) :
    Continuous (fun p : FrameBase τ => growth K hd hs p i) := by
  have h : Continuous (fun p : FrameBase τ => start p i) := start_continuous i
  have H := wz_coordinate_continuous K hd hs (h.add (gap_continuous δ i))
  exact H.sub (wz_coordinate_continuous K hd hs h)

theorem growth_seam (hd : 0 < δ) (hs : δ < 1/2) (d : Icc τ (1-τ))
    (u : Bool → Time) (i : Bool) :
    growth K hd hs (topEdge d,u) i = growth K hd hs (bottom d,u) i := by
  unfold growth increase
  rw [wz_seam,start_seam,add_right_comm _ (1 : ℝ),line_add_one,line_add_one,add_sub_add_right_eq_sub]
  rfl

end
end Tame.Ray.Box

end
