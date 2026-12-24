module

public import Intrexagon.ConeShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology MeasureTheory
open scoped NNReal
noncomputable section

variable {X : Type} [MetricSpace X] {D E : Set X} {f : X → ℝ} {g : ℝ → ℝ}
  {x : X} {u v s m a b A B C : ℝ} {K : ℝ≥0}

def tilt (g : ℝ → ℝ) (m s x : ℝ) := s * (g x - m*x)

theorem tilt_lip (h : LipschitzWith K g) (m s : ℝ) :
    LipschitzWith (‖s‖₊ * (K + ‖m‖₊)) (tilt g m s) := by
  have a : LipschitzWith ‖m‖₊ (fun x : ℝ => m*x) := lipschitzWith_smul m
  have b : LipschitzWith ‖s‖₊ (fun x : ℝ => s*x) := lipschitzWith_smul s
  exact b.comp (h.sub a)

theorem Shift.at_record (sh : Shift D f g x u v) (re : Repeats E f x) (ed : E ⊆ D)
    (mono : MonotoneOn (tilt g m s) (f '' E)) (sign : s*u < 0) :
    v ≤ m*u := by
  apply sh.forces re ed
  intro i mi j mj r pos eq
  rcases mul_neg_iff.mp sign with ⟨p,n⟩|⟨n,p⟩
  · have lt := sub_pos.mp (eq.symm ▸ mul_pos pos (neg_pos.mpr n) : 0 < f i - f j)
    have l := mono (mem_image_of_mem f mj) (mem_image_of_mem f mi) lt.le
    unfold tilt at l
    linarith only [le_of_mul_le_mul_left l p]
  have lt := sub_neg.mp (eq.symm ▸ mul_neg_of_pos_of_neg pos (neg_neg_of_pos p) :
    f i - f j < 0)
  have l := mono (mem_image_of_mem f mi) (mem_image_of_mem f mj) lt.le
  unfold tilt at l
  have q := neg_le_neg l
  rw [← neg_mul,← neg_mul] at q
  linarith only [le_of_mul_le_mul_left q (neg_pos.mpr n)]

theorem Opposed.record_sign (o : Opposed D f g A B C)
    (ex : x ∈ E) (re : Repeats E f x) (ed : E ⊆ D)
    (mono : MonotoneOn (tilt g m s) (f '' E)) :
    0 ≤ s * (C*f x - A) * (C*g (f x) - B - m * (C*f x - A)) := by
  obtain ⟨d,nd,q,r⟩ := o x (ed ex)
  let U := d * (C*f x - A)
  let V := d * (C*g (f x) - B)
  have ok : 0 ≤ s * U * (V - m*U) := by
    rcases lt_trichotomy (s*U) 0 with lt|eq|gt
    · exact mul_nonneg_of_nonpos_of_nonpos lt.le (sub_nonpos.mpr (q.at_record re ed mono lt))
    · rw [eq,zero_mul]
    have le : -V ≤ m * -U := r.at_record re ed mono (by rw [mul_neg]; exact neg_neg_of_pos gt)
    rw [mul_neg,neg_le_neg_iff] at le
    exact mul_nonneg gt.le (sub_nonneg.mpr le)
  apply (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero nd)).mp
  convert ok using 1
  unfold U V
  ring

theorem Opposed.intermediate (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a ≤ b) (cover : Icc a b ⊆ f '' D)
    (rise : tilt g m s a < tilt g m s b) :
    ∃ w ∈ Icc a b, tilt g m s w ∈ Icc (tilt g m s a) (tilt g m s b) ∧
      0 ≤ s * (C*w - A) * (C*g w - B - m * (C*w - A)) := by
  let G := records (tilt g m s) a b
  let E := D ∩ f ⁻¹' G
  have l := tilt_lip hg m s
  have c : IsCompact E := cp.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed cp.isClosed (records_compact l.continuous).isClosed)
    inter_subset_left
  have full : G ⊆ f '' E := by
    intro y my
    obtain ⟨x,mx,rfl⟩ := cover my.1
    exact ⟨x,⟨mx,my⟩,rfl⟩
  have pos := (records_pos l ab rise).trans_le (measure_mono full)
  obtain ⟨x,mx,r⟩ := repeated_lift c (cf.mono inter_subset_left) pos
  have atx : f x ∈ G := mx.2
  refine ⟨f x,atx.1,atx.2.1,o.record_sign mx r inter_subset_left ?_⟩
  exact records_mono.mono (image_subset_iff.mpr inter_subset_right)

end
end Tame.Graph

end
