module

public import Intrexagon.TiltedRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology MeasureTheory
open scoped NNReal
noncomputable section

variable {X : Type} [MetricSpace X] {D : Set X} {f : X → ℝ} {g : ℝ → ℝ}
  {s m a b A B C : ℝ} {K : ℝ≥0}

def passes (g : ℝ → ℝ) (a b A B C s : ℝ) : Set ℝ :=
  {r | ∃ w ∈ Icc a b, tilt g r s w ∈ Icc (tilt g r s a) (tilt g r s b) ∧
    0 ≤ s * (C*w - A) * (C*g w - B - r * (C*w - A))}

theorem passes_closed (cg : Continuous g) :
    IsClosed (passes g a b A B C s) := by
  let I := Icc a b
  let T : Set (ℝ × I) := {p | tilt g p.1 s a ≤ tilt g p.1 s p.2} ∩
    {p | tilt g p.1 s p.2 ≤ tilt g p.1 s b} ∩
    {p | 0 ≤ s * (C*p.2.val-A) * (C*g p.2.val - B - p.1 * (C*p.2.val - A))}
  have ct : IsClosed T := by
    unfold T tilt
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le continuous_const (by fun_prop))
  have e : passes g a b A B C s = Prod.fst '' T := by
    ext r
    constructor
    · rintro ⟨w,mw,⟨l,u⟩,h⟩
      exact ⟨(r,⟨w,mw⟩),⟨⟨l,u⟩,h⟩,rfl⟩
    rintro ⟨⟨r,⟨w,mw⟩⟩,⟨⟨l,u⟩,h⟩,rfl⟩
    exact ⟨w,mw,⟨l,u⟩,h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ ct

theorem Opposed.chord_test (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a < b) (cover : Icc a b ⊆ f '' D)
    (ch : g b - g a = m * (b-a)) (ns : s ≠ 0) :
    ∃ w ∈ Icc a b, 0 ≤ s * (C*w - A) * (C*g a - B - m * (C*a - A)) := by
  have passing : m ∈ passes g a b A B C s := by
    apply isClosed_iff_frequently.mp (passes_closed hg.continuous)
    have rise (r : ℝ) (p : 0 < s * (m-r)) : r ∈ passes g a b A B C s := by
      apply o.intermediate cp cf hg ab.le cover
      apply sub_pos.mp
      have q : tilt g r s b - tilt g r s a = s * (m-r) * (b-a) := by
        unfold tilt
        rw [sub_eq_iff_eq_add.mp ch]
        ring
      rw [q]
      exact mul_pos p (sub_pos.mpr ab)
    rcases ns.lt_or_gt with l|l
    · exact (frequently_gt_nhds m).mono fun r mr =>
        rise r (mul_pos_of_neg_of_neg l (sub_neg.mpr mr))
    exact (frequently_lt_nhds m).mono fun r rm => rise r (mul_pos l (sub_pos.mpr rm))
  obtain ⟨w,wm,⟨lo,hi⟩,p⟩ := passing
  have e : tilt g m s b = tilt g m s a := by
    unfold tilt
    congr 1
    linarith only [ch]
  have ew := hi.antisymm (e.le.trans lo)
  rw [e] at ew
  unfold tilt at ew
  have q := mul_left_cancel₀ ns ew
  have z : C*g w - B - m * (C*w - A) = C*g a - B - m * (C*a - A) := by
    linarith only [congrArg (fun y => C*y) q]
  rw [z] at p
  exact ⟨w,wm,p⟩

theorem Opposed.line_on (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a < b) (cover : Icc a b ⊆ f '' D)
    {d : ℝ} (sign : ∀ x ∈ Icc a b, 0 < d*(C*x-A)) :
    ∃ m c, ∀ w ∈ Icc a b, g w = m*w + c := by
  have ma := left_mem_Icc.mpr ab.le
  obtain ⟨hd,ne⟩ := mul_ne_zero_iff.mp (sign a ma).ne'
  let r := (C*g a - B)/(C*a-A)
  refine ⟨r,g a-r*a,?_⟩
  intro y my
  rcases my.1.eq_or_lt with rfl|lt
  · ring
  let m := (g y-g a)/(y-a)
  have eq : g y-g a = m*(y-a) := (div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')).symm
  have sub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right my.2
  have rm : r = m := by
    apply (div_eq_iff ne).mpr
    by_contra bad
    let e := C*g a - B - m*(C*a - A)
    have nz : -(d*e) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hd (sub_ne_zero.mpr bad))
    obtain ⟨w,mw,p⟩ := o.chord_test cp cf hg lt (sub.trans cover) eq nz
    change 0 ≤ -(d*e) * (C*w-A) * e at p
    rw [neg_mul,neg_mul,mul_right_comm d e,mul_assoc,neg_nonneg] at p
    exact p.not_gt (mul_pos (sign w (sub mw)) (mul_self_pos.mpr (sub_ne_zero.mpr bad)))
  rw [rm]
  linarith only [eq]

theorem Opposed.segment (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a < b) (cover : Icc a b ⊆ f '' D)
    (nonzero : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ∃ l r m d : ℝ, a < l ∧ l < r ∧ r < b ∧ ∀ w ∈ Icc l r, g w = m*w + d := by
  obtain ⟨x,mx,nx⟩ : ∃ x ∈ Ioo a b, C*x-A ≠ 0 := by
    by_contra! van
    obtain ⟨x,ax,xb⟩ := exists_between ab
    obtain ⟨y,xy,yb⟩ := exists_between xb
    have p := van x ⟨ax,xb⟩
    have q := van y ⟨ax.trans xy,yb⟩
    have c : C = 0 := (mul_eq_zero.mp (show C*(x-y) = 0 by linarith only [p,q])).resolve_right
      (sub_ne_zero.mpr xy.ne)
    have z : A = 0 := by simpa [c] using p.symm
    have vol : 0 < volume (Icc a b) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ab)
    obtain ⟨w,mw,re⟩ := repeated_lift cp cf (vol.trans_le (measure_mono cover))
    have vertical {v} (h : Shift D f g w 0 v) : v ≤ 0 := by
      rw [← mul_zero (0:ℝ)]
      refine h.forces re (Subset.refl _) 0 ?_
      intro i _ j _ r _ e
      rw [neg_zero,mul_zero] at e
      simp [sub_eq_zero.mp e]
    obtain ⟨t,nt,h,k⟩ := o w mw
    simp only [c,z,zero_mul,sub_zero,mul_zero,neg_zero] at h k
    have l := (vertical h).antisymm (neg_nonpos.mp (vertical k))
    have u : B = 0 := by simpa using (mul_eq_zero.mp l).resolve_left nt
    exact nonzero.elim (· z) fun b => b.elim (· u) (· c)
  have ctr : Continuous (fun w : ℝ => C*w-A) := by fun_prop
  have keep := ((ctr.tendsto x).const_mul (C*x-A)).eventually_const_lt (mul_self_pos.mpr nx)
  obtain ⟨l,r,⟨lx,xr⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (keep.and (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mx)))
  obtain ⟨u,lu,ux⟩ := exists_between lx
  obtain ⟨v,xv,vr⟩ := exists_between xr
  have uv := ux.trans xv
  have sub := Icc_subset_Ioo lu vr
  have all (w) (mw : w ∈ Icc u v) := inc (sub mw)
  have inside : Icc u v ⊆ Icc a b := fun w h => Ioo_subset_Icc_self (all w h).2
  obtain ⟨m,d,linear⟩ := o.line_on cp cf hg uv (inside.trans cover)
    (d := C*x-A) (fun w mw => (all w mw).1)
  exact ⟨u,v,m,d,(all u (left_mem_Icc.mpr uv.le)).2.1,uv,(all v
    (right_mem_Icc.mpr uv.le)).2.2,linear⟩

end
end Tame.Graph

end
