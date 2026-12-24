module

public import Intrexagon.FourPieces
public import Intrexagon.LocalCylinder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Metric Turn PL
noncomputable section

structure Capped (H : Strip ≃ₜ Strip) (r : Z → ℝ) : Prop extends Rising H where
  bot : ∀ u ∈ disk, (H (-1,u)).1 = -1
  seam : ∀ u ∈ disk, (H (r u,u)).1 = 0
  top : ∀ u ∈ disk, (H (1,u)).1 = 1

variable {H : Strip ≃ₜ Strip} {r : Z → ℝ} {k : ℝ → Strip} {L l t u R : ℝ}

theorem capped (cr : Continuous r) (b : ∀ v ∈ disk, -1 < r v)
    (d : ∀ v ∈ disk, r v < 1) : ∃ H, Capped H r := by
  have four : Bands 1 (fun _ => -1) r r (fun _ => 1) :=
    ⟨zero_lt_one,continuous_const,cr,cr,continuous_const,b,fun _ _ => le_rfl,d,
      fun _ hv => iff_of_true rfl (disk_mem.mp hv)⟩
  obtain ⟨G,g,levels⟩ := four.match_heights
  refine ⟨G,g,fun _ h => (levels _ h).1,?_,fun _ h => (levels _ h).2.2.2⟩
  intro v hv
  exact (levels v hv).2.2.1.trans ((notch_bounds zero_lt_one hv).2.2.mpr (disk_mem.mp hv))

namespace Capped
variable (h : Capped H r)
include h

theorem height {x : Strip} (hx : x.2 ∈ disk) : |(H x).1| < 1 ↔ |x.1| < 1 := by
  have lo := h.iff_lt (-1,x.2) x rfl
  have hi := h.iff_lt x (1,x.2) rfl
  rw [h.bot _ hx] at lo
  rw [h.top _ hx] at hi
  rw [abs_lt,abs_lt,lo,hi]

theorem closed (x : Strip) : ‖H x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [box_closed,box_closed,h.base]
  by_cases d : x.2 ∈ disk
  · have lo := h.iff_lt x (-1,x.2) rfl
    have hi := h.iff_lt (1,x.2) x rfl
    rw [h.bot _ d] at lo
    rw [h.top _ d] at hi
    rw [abs_le,abs_le]
    simp only [← not_lt,lo,hi]
  simp only [d,and_false]

theorem inside (x : Strip) : ‖H x‖ < 1 ↔ ‖x‖ < 1 := by
  rw [box_open,box_open,h.base]
  exact and_congr_left fun small => h.height (disk_mem.mpr small.le)

theorem window (w : Window k L l u R) : Window (H ∘ k) L l u R := by
  refine ⟨w.la,w.ab,w.br,w.len,?_,?_,?_⟩
  · exact fun i hi => (h.inside _).mpr (w.inner i hi)
  · intro i hi small
    have b := (h.closed _).mp small
    exact (h.height (box_closed.mp b).2).mpr (w.ends i hi b)
  · intro i hi
    exact lt_of_not_ge fun a => (w.remote i hi).not_ge ((h.closed _).mp a)

theorem before {P Q : Set ℝ} (b : Before k P Q) : Before (H ∘ k) P Q := by
  intro i hi j hj ni nj eq
  change (H (k i)).2 = (H (k j)).2 at eq
  rw [h.base,h.base] at eq
  exact le_of_not_gt fun bad => (b _ hi _ hj ((h.closed _).mp ni)
    ((h.closed _).mp nj) eq).not_gt ((h.iff_lt _ _ eq.symm).mp bad)

theorem negative {x : Strip} (hx : x.2 ∈ disk) (low : x.1 < r x.2) :
    (H x).1 < 0 := (h.lt x (r x.2,x.2) rfl low).trans_eq (h.seam _ hx)

theorem positive {x : Strip} (hx : x.2 ∈ disk) (high : r x.2 < x.1) :
    0 < (H x).1 := (h.seam _ hx).symm.trans_lt (h.lt (r x.2,x.2) x rfl high)

end Capped

structure Paired (k : ℝ → Strip) (L l t u R : ℝ) : Prop where
  lt : l < t
  tu : t < u
  zero : k t = 0
  halves : Before k (Icc L t) (Icc t R)
  lc : Compared k (Icc L l) (Icc l t)
  rc : Compared k (Icc t u) (Icc u R)

namespace Paired

theorem level (q : Paired k L l t u R) (w : Window k L l u R)
    (c : Continuous k) (inj : InjOn k (Icc L R)) :
    ∃ H : Strip ≃ₜ Strip, ∃ r, Capped H r ∧ Four (H ∘ k) L l t u R := by
  let A := Chunk k (Icc L t)
  let B := Chunk k (Icc t R)
  have tl := w.la.trans q.lt
  have tr := q.tu.trans w.br
  have a := Icc_subset_Icc (le_refl L) tr.le
  have b := Icc_subset_Icc tl.le (le_refl R)
  have va := w.bound a
  have vb := w.bound b
  have low : Under (A ∪ cap (-1)) (B ∪ cap 1) := by
    rintro p (ha|hp) y (hb|hy) e
    · exact q.halves.under p ha y hb e
    · exact (abs_lt.mp (va _ ha)).2.le.trans (cap_mem.mp hy).1.ge
    · exact (cap_mem.mp hp).1.le.trans (abs_lt.mp (vb _ hb)).1.le
    · rw [(cap_mem.mp hp).1,(cap_mem.mp hy).1]
      norm_num
  obtain ⟨r,cr,s⟩ := pair ((Chunk.compact c isCompact_Icc).union (cap_compact _))
    ((Chunk.compact c isCompact_Icc).union (cap_compact _))
    ((cap_exists _).mono subset_union_right) ((cap_exists _).mono subset_union_right) low
  have bot (v : Z) (hv : v ∈ disk) : -1 < r v := by
    apply s.lt_left (p := (-1,v)) (Or.inr (cap_mem.mpr ⟨rfl,hv⟩))
    rintro (e|e)
    · exact (lt_irrefl _ (abs_lt.mp (vb _ e)).1)
    exact (by norm_num : (-1:ℝ) ≠ 1) (cap_mem.mp e).1
  have top (v : Z) (hv : v ∈ disk) : r v < 1 := by
    apply s.lt_right (p := (1,v)) (Or.inr (cap_mem.mpr ⟨rfl,hv⟩))
    rintro (e|e)
    · exact (lt_irrefl _ (abs_lt.mp (va _ e)).2)
    exact (by norm_num : (1:ℝ) ≠ -1) (cap_mem.mp e).1
  obtain ⟨F,f⟩ := capped cr bot top
  refine ⟨F,r,f,q.lt,q.tu,?_,?_,?_,q.lc.imp f.before f.before,q.rc.imp f.before f.before⟩
  · have z : ‖k t‖ ≤ 1 := (w.inner _ ⟨q.lt.le,q.tu.le⟩).le
    have e := s.touch (p := k t)
      (Or.inl (Chunk.mem.mpr ⟨⟨t,⟨tl.le,le_rfl⟩,rfl⟩,z⟩))
      (Or.inl (Chunk.mem.mpr ⟨⟨t,⟨le_rfl,tr.le⟩,rfl⟩,z⟩))
    have hz := f.seam _ (box_closed.mp z).2
    rw [e] at hz
    exact Prod.ext hz ((f.base _).trans (congrArg Prod.snd q.zero))
  · intro i h sm
    have d := (f.closed _).mp sm
    have ai : k i ∈ A := Chunk.mem.mpr ⟨mem_image_of_mem _ (Ico_subset_Icc_self h),d⟩
    apply f.negative (box_closed.mp d).2
    apply s.lt_left (Or.inl ai)
    rintro (bi|bi)
    · obtain ⟨⟨j,hj,eq⟩,_⟩ := Chunk.mem.mp bi
      have e := inj (b hj) (a (Ico_subset_Icc_self h)) eq
      exact h.2.not_ge (e ▸ hj.1)
    exact (abs_lt.mp (va _ ai)).2.ne (cap_mem.mp bi).1
  · intro i h sm
    have d := (f.closed _).mp sm
    have bi : k i ∈ B := Chunk.mem.mpr ⟨mem_image_of_mem _ (Ioc_subset_Icc_self h),d⟩
    apply f.positive (box_closed.mp d).2
    apply s.lt_right (Or.inl bi)
    rintro (ai|ai)
    · obtain ⟨⟨j,hj,eq⟩,_⟩ := Chunk.mem.mp ai
      have e := inj (a hj) (b (Ioc_subset_Icc_self h)) eq
      exact h.1.not_ge (e ▸ hj.2)
    exact (abs_lt.mp (vb _ bi)).1.ne' (cap_mem.mp ai).1

end Paired

end
end Tame.Stack

end
