module

public import CanonicalSection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {P I : Set Space} {E : PlaneEquation P} {a b : ℝ}
    {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}

private theorem FullArc.between (h : FullArc K P I E a b) {p q : Icc a b} {s t : ℝ}
    (e : K.curve p = K.curve s) (f : K.curve q = K.curve t) (pq : p ≤ q)
    (st : s < t) (ts : t < s + 1) : ∀ r ∈ Icc s t, K.curve r ∈ I := by
  have per := period_of_curve_eq e.symm
  have short := h.short
  have eq : t + (p.val-s) = q.val :=
    knot_eq_of_close K ((per t).trans f.symm)
      (by linarith only [ts,show p.val ≤ q.val from pq])
      (by linarith only [st,short,p.property.1,q.property.2])
  rintro r ⟨l,u⟩
  rw [← per r]
  exact h.arc _ ⟨by linarith only [l,p.property.1],by linarith only [u,eq,q.property.2]⟩

theorem fixed_order (same : A.I = A.J) {F : PlaneEquation A.P}
    (h : FullArc K A.P A.I F a b)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k))) :
    ∃ rev : Bool, ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      Band K A.I (A.clock6 z) rev := by
  let D := A.test m n k
  let C := connectedComponent (A.b (cell m n k))
  letI : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponent
  have order (u : D.S) : A.clock6 u 0 < A.clock6 u 3 ∧ A.clock6 u 3 < A.clock6 u 0 + 1 := by
    obtain ⟨a,b,c,d,e⟩ := A.clock_order u
    exact ⟨a.trans b,c.trans (d.trans e)⟩
  have lift (v : C) : ∃ p q : Icc a b, K.curve p = v.val.val 0 ∧
      K.curve q = v.val.val 2 ∧ p ≠ q := by
    obtain ⟨v,hv⟩ := v
    obtain ⟨z,rfl⟩ : ∃ z : D.S, D.base z = v := by
      rcases v.property with ⟨_,⟨w,hw,rfl⟩,e⟩
      exact ⟨⟨w,hw⟩,Subtype.ext e⟩
    obtain ⟨l,_,r,_⟩ := A.pin.ends _ _ hv
    rw [← same] at r
    let t := A.clock6 z
    obtain ⟨p,hp,ep⟩ := h.cover (t 0) l
    obtain ⟨q,hq,eq⟩ := h.cover (t 3) r
    refine ⟨⟨p,hp⟩,⟨q,hq⟩,ep,eq,?_⟩
    exact fun e => knot_distinct K (order z).1 (order z).2
      (ep.symm.trans ((congrArg K.curve (congrArg Subtype.val e)).trans eq))
  choose p q ep eq ne using lift
  have inj : Function.Injective (fun u : Icc a b => K.curve u) := by
    intro u v e
    exact Subtype.ext (knot_eq_of_close K e
      (u.property.2.trans_lt (h.short.trans_le (add_le_add_left v.property.1 1)))
      (v.property.2.trans_lt (h.short.trans_le (add_le_add_left u.property.1 1))))
  have emb := ((K.continuous.comp continuous_subtype_val).isClosedEmbedding inj).isEmbedding
  have cont (i : Fin 4) : Continuous (fun v : C => v.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  have cp : Continuous p := emb.continuous_iff.mpr ((cont 0).congr fun v => (ep v).symm)
  have cq : Continuous q := emb.continuous_iff.mpr ((cont 2).congr fun v => (eq v).symm)
  by_contra! bad
  obtain ⟨z,hz,fail⟩ := bad false
  obtain ⟨w,hw,fail'⟩ := bad true
  have front : p ⟨D.base z,hz⟩ ≤ q ⟨D.base z,hz⟩ := by
    by_contra! lt
    let t := A.clock6 z
    have e : K.curve (p ⟨D.base z,hz⟩) = K.curve (t 0 + 1) :=
      (ep _).trans (K.periodic _).symm
    have arc := h.between (s := t 3) (eq _) e lt.le (order z).2 (add_lt_add_left (order z).1 1)
    apply fail
    rintro s ⟨l,r⟩
    rcases le_total s (t 0 + 1) with u|u
    · exact arc s ⟨l,u⟩
    rw [← K.periodic.sub_eq s]
    exact (trim _ hz).1 false _ ⟨le_sub_iff_add_le.mpr u,sub_le_iff_le_add.mpr r⟩
  have rear : q ⟨D.base w,hw⟩ ≤ p ⟨D.base w,hw⟩ := by
    by_contra! lt
    let t := A.clock6 w
    have arc := h.between (s := t 0) (t := t 3) (ep _) (eq _) lt.le (order w).1 (order w).2
    apply fail'
    rintro s ⟨l,r⟩
    rcases le_total s (t 3) with u|u
    · exact arc s ⟨l,u⟩
    rw [same]
    exact (trim _ hw).1 true s ⟨u,r⟩
  obtain ⟨v,e⟩ := intermediate_value_univ₂ cp cq front rear
  exact ne v e

end
end Tame.Ray.Box.Common

end
