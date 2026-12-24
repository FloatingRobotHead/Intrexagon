module

public import LateMarker

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def Reads (rev : Bool) (v : Fin 5 → ℝ) : Prop :=
  let i := firstLabel rev c.i c.j
  let j := lastLabel rev c.i c.j
  (∃ᶠ x in 𝓝 (v (slot i)),
      0 < ((if rev then other else a) * Model.orient i) * (E.H (K.curve x) - E.d)) ∧
    (∃ᶠ x in 𝓝 (v (slot j)),
      0 < ((if rev then a else other) * Model.orient j) * (E.H (K.curve x) - E.d))

theorem late_arm (ht : c.lateTrim) (rev : Bool)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (no : ¬ Minor.HasCertificate K) (F : PlaneEquation A.P) :
    ∀ᶠ k in atTop, ∀ b : Bool,
      (∀ v, c.Reads rev v → TestSigns b (fun x => F.H (K.curve x)) F.d v) →
      ∀ x ∈ Window b (c.actualFive rev k), F.H (K.curve x) ≤ F.d := by
  have move := c.moving_marker F.plane pen (fiveOrder c.order rev) (c.selected_distinct ht rev)
    (read_curve K c.t c.collapse rev c.i) (read_curve K c.t c.collapse rev c.j)
    _ (fiveOrder c.order rev).stable
  filter_upwards [(c.actual_conv rev).eventually move,c.actual_interiors ht rev]
    with k fit ins b test x win
  by_contra! above
  have on := c.actual_plane F rev k
  obtain ⟨v,ord,save,left,pl,pent⟩ := fit on
    (fun i hi hj => subset_closure (ins i hi hj)) x above.ne'
  have right (i) : x < v i ↔ x < c.actualFive rev k i := by
    have ne₁ : v i ≠ x := fun h => above.ne' (h ▸ pl i)
    have ne₂ : c.actualFive rev k i ≠ x := fun h => above.ne' (h ▸ on i)
    rw [← not_le,← not_le,le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left ne₁,or_iff_left ne₂,left]
  have both (i j : Fin 5) :
      x ∈ uIoo (v i) (v j) ↔ x ∈ uIoo (c.actualFive rev k i) (c.actualFive rev k j) := by
    simp only [uIoo_eq_union,mem_union,mem_Ioo,left,right]
  have inserted : Inserted b x v := by
    cases b
    · exact ord.marked ((both 1 2).mpr win)
    · exact ord.before ((both 0 1).mpr win)
  apply no
  refine pent.trefoil inserted pl above (test v ?_)
  have sg :
      (∃ᶠ x in 𝓝 (v (slot (readLabel rev c.i))),
        0 < (a * Model.orient c.i) * (E.H (K.curve x) - E.d)) ∧
      (∃ᶠ x in 𝓝 (v (slot (readLabel rev c.j))),
        0 < (other * Model.orient c.j) * (E.H (K.curve x) - E.d)) := by
    rcases save with h|h
    · rw [h.1,h.2]
      exact c.actual_signs ht rev k
    rw [h.1,h.2]
    exact ⟨read_side E c.collapse rev c.i c.limiting_signs.2.1,
      read_side E c.collapse rev c.j c.limiting_signs.2.2⟩
  cases rev
  · exact sg
  simpa only [Reads,firstLabel,lastLabel,readLabel,ite_true,mirror_orient] using And.symm sg

end
end Tame.Ray.Box.ScaleArray.Cluster

end
