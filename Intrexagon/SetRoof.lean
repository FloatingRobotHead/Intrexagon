module

public import Intrexagon.Roof
public import Intrexagon.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn
noncomputable section

variable {A B C : Set Strip} {D : Set Z} {r : Z → ℝ}

def Under (A B : Set Strip) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → p.1 ≤ q.1

def Splits (A B : Set Strip) (r : Z → ℝ) : Prop :=
  (∀ p ∈ A, p.1 ≤ r p.2 ∧ (p.1 = r p.2 → p ∈ B)) ∧
  (∀ p ∈ B, r p.2 ≤ p.1 ∧ (r p.2 = p.1 → p ∈ A))

theorem pair (ca : IsCompact A) (cb : IsCompact B) (na : A.Nonempty) (nb : B.Nonempty)
    (ab : Under A B) : ∃ r, Continuous r ∧ Splits A B r := by
  let : Nonempty A := na.to_subtype
  let : Nonempty B := nb.to_subtype
  let : CompactSpace A := isCompact_iff_compactSpace.mp ca
  let : CompactSpace B := isCompact_iff_compactSpace.mp cb
  obtain ⟨r,cr,left,right⟩ := Vertical.roof
    (show Continuous (fun p : A => p.val.2) from continuous_subtype_val.snd)
    (show Continuous (fun p : A => p.val.1) from continuous_subtype_val.fst)
    (show Continuous (fun p : B => p.val.2) from continuous_subtype_val.snd)
    (show Continuous (fun p : B => p.val.1) from continuous_subtype_val.fst)
    (fun p q => ab _ p.property _ q.property)
  refine ⟨r,cr,?_,?_⟩
  · intro p hp
    refine ⟨(left ⟨p,hp⟩).1,?_⟩
    intro eq
    obtain ⟨q,hq,zq⟩ := (left ⟨p,hp⟩).2 eq
    exact (show q.val = p from Prod.ext zq hq) ▸ q.property
  · intro p hp
    refine ⟨(right ⟨p,hp⟩).1,?_⟩
    intro eq
    obtain ⟨q,hq,zq⟩ := (right ⟨p,hp⟩).2 eq
    exact (show q.val = p from Prod.ext zq hq) ▸ q.property

theorem Splits.lt_left (s : Splits A B r) {p : Strip} (ha : p ∈ A) (hb : p ∉ B) :
    p.1 < r p.2 := (s.1 p ha).1.lt_of_ne (fun eq => hb ((s.1 p ha).2 eq))

theorem Splits.lt_right (s : Splits A B r) {p : Strip} (hb : p ∈ B) (ha : p ∉ A) :
    r p.2 < p.1 := (s.2 p hb).1.lt_of_ne (fun eq => ha ((s.2 p hb).2 eq))

theorem Splits.touch (s : Splits A B r) {p : Strip} (ha : p ∈ A) (hb : p ∈ B) :
    r p.2 = p.1 := le_antisymm (s.2 p hb).1 (s.1 p ha).1

structure Ordered (A B C : Set Strip) : Prop where
  ab : Under A B
  bc : Under B C
  ac : Under A C
  gap : Disjoint A C

theorem Ordered.roofs (h : Ordered A B C) (ca : IsCompact A) (cb : IsCompact B)
    (cc : IsCompact C) (na : A.Nonempty) (nc : C.Nonempty) (cd : IsCompact D) :
    ∃ r s, Continuous r ∧ Continuous s ∧ Splits A (B ∪ C) r ∧ Splits (A ∪ B) C s ∧
    ∀ u ∈ D, r u < s u := by
  have ab : Under A (B ∪ C) := by
    rintro p ha q (hb|hc)
    · exact h.ab p ha q hb
    · exact h.ac p ha q hc
  obtain ⟨r,cr,lo⟩ := pair ca (cb.union cc) na (nc.mono subset_union_right) ab
  let G := (fun u => (r u,u)) '' D
  have cg : IsCompact G := cd.image (cr.prodMk continuous_id)
  have above (p) (hc : p ∈ C) : r p.2 < p.1 :=
    lo.lt_right (Or.inr hc) (fun hp => disjoint_left.mp h.gap hp hc)
  have bc : Under ((A ∪ B) ∪ G) C := by
    rintro p ((ha|hb)|⟨u,_,rfl⟩) q hc e
    · exact h.ac p ha q hc e
    · exact h.bc p hb q hc e
    · exact (congrArg r e).le.trans (above q hc).le
  obtain ⟨s,cs,hi⟩ := pair ((ca.union cb).union cg) cc
    (na.mono (subset_union_left.trans subset_union_left)) nc bc
  have out (u : Z) : (r u,u) ∉ C := fun hc => (lt_irrefl (r u)) (above _ hc)
  refine ⟨r,s,cr,cs,lo,⟨fun p hp => ?_,fun p hc => ?_⟩,fun u hu => ?_⟩
  · exact hi.1 p (Or.inl hp)
  · refine ⟨(hi.2 p hc).1,fun e => ?_⟩
    rcases (hi.2 p hc).2 e with ok|⟨u,_,rfl⟩
    · exact ok
    · exact False.elim (out _ hc)
  · exact hi.lt_left (Or.inr ⟨u,hu,rfl⟩) (out u)

end
end Tame.Stack

end
