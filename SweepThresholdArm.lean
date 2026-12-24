module

public import PersistentArc
public import SweepSeamCurve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t r : ℝ} {m n k : ℕ}

private theorem side_iff_hit (z : (A.test m n k).S) {q d : ℝ}
    (eq : A.hitPoint rev z = point K rev q) :
    (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) d ↔
      ∃ᶠ u in 𝓝 q, 0 < d * height K E rev u := by
  let v := A.clock6 z (if rev then 5 else 2)
  have e : K.curve v = K.curve (orientTime rev q) := eq
  have sign := splice_sign e (fun x => d * (E.H x - E.d))
  refine Iff.trans (by cases rev <;> rfl) (Iff.trans sign ?_)
  rw [Displacement.upAt,mem_closure_iff_frequently]
  cases rev
  · rfl
  change (∃ᶠ u in 𝓝 ((Homeomorph.neg ℝ) q), 0 < d * (E.H (K.curve u) - E.d)) ↔ _
  rw [← (Homeomorph.neg ℝ).map_nhds_eq q,frequently_map]
  rfl

theorem Persistent.positive_side (h : Persistent A E rev x y t)
    (z : (A.test m n k).S) (eq : A.hitPoint rev z = point K rev t) :
    (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) 1 :=
  (side_iff_hit (E := E) z eq).mpr (h.positive.mono fun _ hu => by simpa using hu.2)

theorem Persistent.split_hit (h : Persistent A E rev x y t)
    (hr : r ∈ Ioo t y) (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    (A.hitPoint rev z ∈ A.I ∪ point K rev '' Icc x r ∧
      ((A.test m n k).side E.H E.d z.val (if rev then 5 else 0) 1 →
        A.hitPoint rev z ∈ point K rev '' Icc t r)) ∨
    (A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc r y ∧
      ¬ (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) (-1)) := by
  obtain ⟨q,eq,_,whereAt⟩ := h.arm.place_hit z hz
  have inactive (flat : ∀ᶠ u in 𝓝 q, height K E rev u = 0) {d : ℝ}
      (side : (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) d) : False := by
    obtain ⟨u,p,e⟩ := (((side_iff_hit (E := E) z eq.symm).mp side).and_eventually flat).exists
    exact p.ne' (by rw [e,mul_zero])
  rcases whereAt with ⟨_,hi,flat⟩|mid|⟨_,hj,flat⟩
  · exact Or.inl ⟨Or.inl hi,fun side => (inactive flat side).elim⟩
  · have rel := h.arm.gap.relative (t := q) mid
    rcases le_or_gt q r with l|l
    · refine Or.inl ⟨Or.inr ⟨q,⟨mid.1,l⟩,eq⟩,fun side => ⟨q,⟨?_,l⟩,eq⟩⟩
      by_contra! qt
      have up := (side_iff_hit (E := E) z eq.symm).mp side
      obtain ⟨u,p,inside,b⟩ := (up.and_eventually (rel.and (gt_mem_nhds qt))).exists
      rw [one_mul] at p
      exact p.not_ge (h.before u ⟨(inside p.ne').1,b⟩)
    refine Or.inr ⟨Or.inr ⟨q,⟨l.le,mid.2⟩,eq⟩,?_⟩
    intro side
    have sq : t < q := hr.1.trans l
    have down := (side_iff_hit (E := E) z eq.symm).mp side
    obtain ⟨u,p,inside,b⟩ := (down.and_eventually (rel.and (lt_mem_nhds sq))).exists
    have neg := neg_of_mul_pos_right p (by linarith : (-1:ℝ) ≤ 0)
    exact neg.not_ge (h.after u ⟨b,(inside neg.ne).2⟩)
  exact Or.inr ⟨Or.inl hj,fun side => inactive flat side⟩

end
end Tame.Ray.Box.Mixed

end
