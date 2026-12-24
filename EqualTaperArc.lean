module

public import Tame.ChordGap
public import Mathlib.Topology.TietzeExtension

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Metric
noncomputable section
variable {K : Knot} {h : Space → ℝ} {a b x ε : ℝ}

theorem raise_arc (ch : Continuous h) (ab : a < b) (ba : b < a+1)
    (left : x = a ∧ h (K.curve a) = 0 ∧ 0 < h (K.curve b) ∨
      x = b ∧ h (K.curve b) = 0 ∧ 0 < h (K.curve a)) (pos : 0 < ε)
    (small : ∀ s ∈ Icc a b, |h (K.curve s)| < ε/2) :
    ∃ r : Space → ℝ, Continuous r ∧ (∀ y, |r y| < ε) ∧
      (∀ y ∈ K.curve '' Icc a b, y ≠ K.curve x → 0 < h y + r y) ∧
      (∀ y ∈ K.curve '' Icc b (a+1), r y = 0) := by
  classical
  let A := K.curve '' Icc a b
  let B := K.curve '' Icc b (a+1)
  have cb : IsClosed B := (isCompact_Icc.image K.continuous).isClosed
  have nb : B.Nonempty := (nonempty_Icc.mpr ba.le).image _
  let g (y : Space) := max (h y) (min (ε/2) (infDist y B))
  have cg : Continuous g := ch.max (continuous_const.min (continuous_infDist_pt B))
  have ends {y} (hy : y ∈ A) (gy : y ∈ B) :
      (y = K.curve x ∧ h y = 0) ∨ 0 < h y := by
    rcases arc_pair_ends K hy gy with rfl|rfl <;>
      rcases left with ⟨rfl,e,p⟩|⟨rfl,e,p⟩
    · exact .inl ⟨rfl,e⟩
    · exact .inr p
    · exact .inr p
    exact .inl ⟨rfl,e⟩
  have cover : range K.curve = A ∪ B := arc_pair_cover K ab ba
  have overlap (y) (hy : y ∈ A) (gy : y ∈ B) : g y = h y := by
    have nn : 0 ≤ h y := (ends hy gy).elim (fun p => p.2.ge) (fun p => p.le)
    exact max_eq_left ((min_le_right _ _).trans ((infDist_zero_of_mem gy).trans_le nn))
  let f := fun y => if y ∈ A then g y - h y else 0
  have onA (y) (hy : y ∈ A) : f y = g y - h y := if_pos hy
  have onB (y) (hy : y ∈ B) : f y = 0 := by
    by_cases t : y ∈ A
    · rw [onA y t,overlap y t hy,sub_self]
    exact if_neg t
  have cf : ContinuousOn f (range K.curve) := by
    rw [cover]
    have cA : ContinuousOn f A := (cg.sub ch).continuousOn.congr onA
    have cB : ContinuousOn f B := continuousOn_const.congr onB
    exact cA.union_of_isClosed cB (isCompact_Icc.image K.continuous).isClosed
      cb
  let m : C(↥(range K.curve),ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp cf⟩
  have bound (q : ↥(range K.curve)) : m q ∈ Ioo (-ε) ε := by
    change f q.val ∈ _
    rcases (show q.val ∈ A ∪ B from cover ▸ q.property) with l | r
    · rw [onA _ l]
      obtain ⟨s,hs,eq⟩ := l
      have tiny := small s hs
      rw [eq,abs_lt] at tiny
      have up : g q.val ≤ ε/2 := max_le tiny.2.le (min_le_left _ _)
      have down : h q.val ≤ g q.val := le_max_left _ _
      constructor <;> linarith
    rw [onB _ r]
    exact ⟨neg_lt_zero.mpr pos,pos⟩
  obtain ⟨r,br,eq⟩ := m.exists_extension_forall_mem_of_isClosedEmbedding bound
    ⟨0,neg_lt_zero.mpr pos,pos⟩ (knot_compact K).isClosed.isClosedEmbedding_subtypeVal
  have agree (y) (hy : y ∈ range K.curve) : r y = f y := congrFun eq ⟨y,hy⟩
  refine ⟨r,r.continuous,fun y => abs_lt.mpr (br y),?_,
    fun y hy => (agree y (image_subset_range _ _ hy)).trans (onB _ hy)⟩
  intro y hy ne
  rw [agree y (image_subset_range _ _ hy),onA _ hy,add_sub_cancel]
  by_cases gy : y ∈ B
  · rw [overlap _ hy gy]
    exact (ends hy gy).resolve_left fun h => ne h.1
  exact (lt_min (half_pos pos) ((cb.notMem_iff_infDist_pos nb).mp gy)).trans_le (le_max_right _ _)

end
end Tame.Ray.Box.Common

end
