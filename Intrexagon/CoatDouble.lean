module

public import Intrexagon.CoatSlice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
open WeakSakuma Brown
variable {Z : Type*} [TopologicalSpace Z] {h : Z → X} {A : Layer f} {s t : ℝ} {u v : Z}
variable {B : Layer (-f)} {p q : Z × I} (l : Full A h) (r : Full B h)

def span (A : Layer f) (B : Layer (-f)) (h : Z → X) (p : Z × I) :=
  if 1 ≤ 2*p.2.val then cut A h p.1 (2*p.2.val-1) else cut B h p.1 (1-2*p.2.val)

omit [TopologicalSpace Z] in
theorem upper (w : 1 ≤ 2*p.2.val) :
    span A B h p = cut A h p.1 (2*p.2.val-1) := ite_eq_left w

theorem left_time {s : I} (w : 1 ≤ 2*s.val) : 2*s.val-1 ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr w,sub_le_iff_le_add.mpr (by
    rw [← two_mul]; exact mul_le_mul_of_nonneg_left s.property.2 zero_le_two)⟩

theorem right_time {s : I} (w : 2*s.val ≤ 1) : 1-2*s.val ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr w,sub_le_self _ (mul_nonneg zero_le_two s.property.1)⟩

include l r
theorem lower (w : 2*p.2.val ≤ 1) :
    span A B h p = cut B h p.1 (1-2*p.2.val) := by
  rcases w.eq_or_lt with t|t
  · rw [upper t.ge,t,sub_self,l.start,r.start]
  exact ite_eq_right t.not_ge

theorem core (u : Z) : span A B h (u,mid) = h u := by
  rw [upper (by norm_num [mid]),show 2*(u,mid).2.val-1 = 0 by norm_num [mid],l.start]

theorem span_cont : Continuous (span A B h) := by
  have c : Continuous (fun z : Z × I => 2*z.2.val) := continuous_const.mul continuous_snd.subtype_val
  have e : {p : Z × I | 1 ≤ 2*p.2.val} ∪ {p | 2*p.2.val ≤ 1} = univ :=
    eq_univ_of_forall (fun z => le_total 1 (2*z.2.val))
  rw [← continuousOn_univ,← e]
  apply ContinuousOn.union_of_isClosed _ _ (isClosed_le continuous_const c) (isClosed_le c continuous_const)
  · exact (l.run continuous_fst (c.sub continuous_const) (fun z v => left_time (s := z.2) v)).congr
      fun _ m => upper m
  exact (r.run continuous_fst (continuous_const.sub c) (fun z v => right_time (s := z.2) v)).congr
      fun _ m => lower l r m

theorem span_cross (u : 1 ≤ 2*p.2.val) (v : 2*q.2.val ≤ 1)
    (e : span A B h p = span A B h q) : p = q := by
  rw [upper u,lower l r v] at e
  have a := left_time u
  have b := right_time v
  have n : f (cut A h p.1 (2*p.2.val-1)) = 0 := le_antisymm
    (by rw [e]; exact neg_nonneg.mp (r.nonneg b)) (l.nonneg a)
  have w := (l.on_face a).mp n
  rw [e] at n
  have z := (r.on_face (u := q.1) b).mp (neg_eq_zero.mpr n)
  rw [w,z,l.start,r.start] at e
  exact Prod.ext (l.inj e) (Subtype.ext (mul_left_cancel₀ two_ne_zero
    ((sub_eq_zero.mp w).trans (sub_eq_zero.mp z))))

theorem span_inj : Injective (span A B h) := by
  intro x y e
  rcases le_total 1 (2*x.2.val) with u|u <;> rcases le_total 1 (2*y.2.val) with v|v
  · rw [upper u,upper v] at e
    obtain ⟨a,b⟩ := l.unique (left_time u) (left_time v) e
    exact Prod.ext a (Subtype.ext (mul_left_cancel₀ two_ne_zero (sub_left_inj.mp b)))
  · exact span_cross l r u v e
  · exact (span_cross l r v u e.symm).symm
  rw [lower l r u,lower l r v] at e
  obtain ⟨a,b⟩ := r.unique (right_time u) (right_time v) e
  exact Prod.ext a (Subtype.ext (mul_left_cancel₀ two_ne_zero (sub_right_inj.mp b)))

omit l r in
theorem Full.below (k : Full A h) (n : f x ≤ 0) : f (A.E.symm x) < 0 := by
  rcases n.eq_or_lt with j|j
  · obtain ⟨u,rfl⟩ : x ∈ range h := by rw [k.onto]; exact j
    simpa only [k.start] using k.inward (u := u) (left_mem_Ico.mpr zero_lt_one)
  exact lt_of_not_ge fun b => j.not_ge (by simpa using A.keeps _ b)

theorem span_middle :
    span A B h '' middle Z = {x | f (A.E.symm x) < 0} ∩ {x | (-f) (B.E.symm x) < 0} := by
  ext x
  constructor
  · rintro ⟨z,⟨m,n⟩,rfl⟩
    rcases le_total 1 (2*z.2.val) with a|a
    · rw [upper a]
      refine ⟨l.inward ⟨sub_nonneg.mpr a,?_⟩,r.below (neg_nonpos.mpr (l.nonneg (left_time a)))⟩
      rw [sub_lt_iff_lt_add,← two_mul]
      exact mul_lt_mul_of_pos_left n zero_lt_two
    rw [lower l r a]
    exact ⟨l.below (neg_nonneg.mp (r.nonneg (right_time a))),
      r.inward ⟨sub_nonneg.mpr a,sub_lt_self 1 (mul_pos zero_lt_two m)⟩⟩
  rintro ⟨b,c⟩
  have hit (z : ℝ) (m : 0 < z) (n : z < 1+1) :
      ∃ t : I, (0 < t.val ∧ t.val < 1) ∧ 2*t.val = z := by
    have l : z/2 < 1 := (div_lt_one zero_lt_two).mpr (by rwa [← one_add_one_eq_two])
    exact ⟨⟨z/2,(half_pos m).le,l.le⟩,⟨half_pos m,l⟩,mul_div_cancel₀ _ two_ne_zero⟩
  rcases le_total 0 (f x) with t|t
  · obtain ⟨u,s,⟨i,j⟩,e⟩ := l.fills t b
    obtain ⟨a,m,w⟩ := hit (s+1) (add_pos_of_nonneg_of_pos i zero_lt_one) (add_lt_add_left j _)
    refine ⟨(u,a),m,?_⟩
    rw [upper (p := (u,a)) (by rw [Prod.snd,w]; exact le_add_of_nonneg_left i),
      Prod.snd,w,add_sub_cancel_right]
    exact e
  obtain ⟨u,s,⟨i,j⟩,e⟩ := r.fills (neg_nonneg.mpr t) c
  obtain ⟨a,m,w⟩ := hit (1-s) (sub_pos.mpr j)
    ((sub_le_self _ i).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  refine ⟨(u,a),m,?_⟩
  rw [lower l r (p := (u,a)) (by rw [Prod.snd,w]; exact sub_le_self _ i),
    Prod.snd,w,sub_sub_cancel]
  exact e

theorem span_collar [CompactSpace Z] [T2Space X]
    (o : IsOpen {x | f x < 0}) (v : IsOpen {x | 0 < f x}) : Collar (span A B h) := by
  refine ⟨(span_cont l r).isClosedEmbedding (span_inj l r),?_⟩
  rw [span_middle l r]
  simp only [Pi.neg_apply,neg_lt_zero]
  exact (o.preimage A.E.symm.continuous).inter (v.preimage B.E.symm.continuous)

end
end Tame.Coat

end
