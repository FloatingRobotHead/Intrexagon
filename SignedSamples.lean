module

public import FiveSample
public import AxisRequest
public import SignExclude

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {P I J : Set Space} {L : Set (Set Space)}
    {E : PlaneEquation P} {p : Fin 5 → ℝ} {i j : Fin 6} {rev : Bool} {u v : ℝ}

namespace FiveSample

theorem flip (s : FiveSample K I J E rev p i j u v) :
    FiveSample K I J E.flip rev p i j (-u) (-v) := by
  refine ⟨s.lt,s.front,s.rear,s.first,s.last,s.ord,?_,?_,?_,?_⟩
  · intro M off U hU
    obtain ⟨w,h,hi,hj,inP,good⟩ :=
      s.approx M (fun eq => off (congrArg Neg.neg eq)) U hU
    exact ⟨w,h,hi,hj,fun k => congrArg Neg.neg (inP k),good⟩
  · refine s.si.mono fun x hx => ?_
    change 0 < -u * Model.orient i * (- E.H (K.curve x) - -E.d)
    linarith only [hx]
  · refine s.sj.mono fun x hx => ?_
    change 0 < -v * Model.orient j * (- E.H (K.curve x) - -E.d)
    linarith only [hx]
  · intro hi
    obtain ⟨x,hx,neg⟩ := s.start hi
    refine ⟨x,hx,?_⟩
    change 0 < - -u * (-E.H (K.curve x) - -E.d)
    linarith only [neg]

theorem must_start (s : FiveSample K I J E rev p i j u v)
    (no : ¬ Minor.HasCertificate K) (pu : 0 < u) (nv : i ≠ 0 → v < 0)
    (high : ∃ m ∈ uIoo (p 0) (p 2), E.d < E.H (K.curve m)) : i = 0 := by
  by_contra ne
  have groups : ∀ i j : Fin 6, i ≠ 0 → i < j → ¬ (i = 1 ∧ j = 4) → ¬ (i = 2 ∧ j = 3) →
      (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 4 ∨ j = 5)) ∨
      ((i = 1 ∨ i = 4) ∧ j = 5) := by decide
  have si := s.si.mono fun x h => pos_of_mul_pos_right (h.trans_eq (mul_assoc _ _ _)) pu.le
  have sj := s.sj.mono fun x h => neg_of_mul_pos_right (h.trans_eq (mul_assoc _ _ _)) (nv ne).le
  rcases groups i j ne s.lt s.front s.rear with ⟨rfl,jm⟩ | pair
  · obtain ⟨x,hx,n⟩ := s.start rfl
    have low := sub_neg.mp (neg_of_mul_pos_right n (neg_nonpos.mpr pu.le))
    have hi : E.flip.d < E.flip.H (K.curve x) := neg_lt_neg low
    refine exclude_paired no s.ord.five (s.flip.approx _ hi.ne') x hx hi ?_
    intro t vi vj
    rw [← vi] at si
    rw [← vj] at sj
    refine Or.inl ⟨?_,Or.inl ?_⟩
    · rcases jm with rfl|rfl <;> simp [slot,Model.orient,sub_neg] at sj
      · exact Or.inr (sj.mono fun _ h => neg_lt_neg h)
      · exact Or.inl (sj.mono fun _ h => neg_lt_neg h)
    · simp [slot,Model.orient,neg_sub,sub_pos] at si
      exact si.mono fun _ h => neg_lt_neg h
  obtain ⟨x,hx,hi⟩ := high
  refine exclude_paired no s.ord.five (s.approx _ hi.ne') x hx hi ?_
  intro t vi vj
  rw [← vi] at si
  rw [← vj] at sj
  rcases pair with ⟨im,je⟩ | ⟨ie,rfl⟩
  · refine Or.inl ⟨?_,?_⟩
    · rcases im with rfl|rfl <;> simp [slot,Model.orient,sub_pos] at si
      · exact Or.inr si
      · exact Or.inl si
    · rcases je with rfl|rfl <;> simp [slot,Model.orient,neg_sub,sub_neg] at sj
      · exact Or.inl sj
      · exact Or.inr sj
  refine Or.inr ⟨?_,?_⟩
  · rcases ie with rfl|rfl <;> simpa [slot,Model.orient,neg_sub,sub_pos] using si
  · simpa [slot,Model.orient,neg_sub,sub_neg] using sj

private theorem block_tip {b : Bool} (s : FiveSample K I J E rev p 0 j 1 (if b then 1 else -1))
    (no : ¬ Minor.HasCertificate K)
    (high : ∃ m ∈ uIoo (p 0) (p 2), E.d < E.H (K.curve m))
    (near : (∃ᶠ x in 𝓝 (p 1), E.H (K.curve x) < E.d) →
      (∃ y ∈ uIoo (p 1) (tipTime b p), E.d < E.H (K.curve y)) ∨
      ((∃ᶠ y in 𝓝 (p 1), E.d < E.H (K.curve y)) ∧
        (∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ E.H (K.curve x) < E.d))) : False := by
  have neg : ∃ᶠ x in 𝓝 (p 1), E.H (K.curve x) < E.d := by
    simpa [slot,Model.orient,neg_sub,sub_pos] using s.si
  have partner : ∀ t : Fin 5 → ℝ, t (slot j) = p (slot j) →
      Partner b (fun x => E.H (K.curve x)) E.d (t 0) (t 2) (t 3) (t 4) := by
    cases b
    · have r := axis_partner (p := p) (H := E.flip.H) (K := K) (d := E.flip.d) s.lt
        (by simpa using s.flip.sj)
      simpa [Partner,PlaneEquation.flip] using r
    exact axis_partner s.lt (by simpa using s.sj)
  apply no
  rcases near neg with ⟨y,hy,py⟩ | ⟨plus,far⟩
  · have ins : Inserted b y p := by
      cases b
      · exact s.ord.five.marked hy
      rw [uIoo_comm] at hy
      exact s.ord.five.before hy
    refine (s.approx _ py.ne').test ins py ?_
    intro t vi vj
    exact Or.inl ⟨by rw [show t 1 = p 1 from vi]; exact neg,partner t vj⟩
  obtain ⟨m,_,pos⟩ := high
  exact Approximable.split_test (b := b) (j := slot j) (s.approx _ pos.ne') s.ord.five plus far partner

theorem block_end (s : FiveSample K I J E rev p i j 1 (-1))
    (no : ¬ Minor.HasCertificate K) (out : K.curve (p 0) ∉ J) :
    ¬ ArmEnd K E.H E.d J rev := by
  intro endSign
  obtain ⟨high,near⟩ := endSign _ _ _ (ArmTurn.of_order s.ord) out s.last
  have eq := s.must_start no one_pos (fun _ => neg_one_lt_zero) high
  subst i
  exact block_tip (b := false) s no high near

theorem block_start (s : FiveSample K I J E rev p i j 1 (if i = 0 then 1 else -1))
    (no : ¬ Minor.HasCertificate K) (out : K.curve (p 2) ∉ I) :
    ¬ ArmEnd K E.H E.d I (!rev) := by
  intro endSign
  have back : if !rev then p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1
      else p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1 := by
    cases rev <;> exact (ArmTurn.of_order s.ord)
  obtain ⟨high,near⟩ := endSign _ _ _ back out s.first
  rw [uIoo_comm] at high
  have eq := s.must_start no one_pos (fun ne => by simp [ne]) high
  subst i
  simp only [ite_true] at s
  exact block_tip (b := true) s no high near

end FiveSample

end
end Tame.Ray.Box

end
