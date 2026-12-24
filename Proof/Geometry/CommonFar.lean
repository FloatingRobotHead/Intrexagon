module

public import CommonRecord
public import RecordRecovery

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle ScaleArray
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P}

theorem marked_tail (rev : Bool) (P : ∀ k, (A.test m n k).S → Prop)
    (pass : ∀ c : A.Cluster m n E (if rev then -1 else 1) (if rev then 1 else -1),
      c.i = (if rev then 4 else 0) → c.j = (if rev then 5 else 1) →
      ∀ᶠ k in atTop, Marked A E rev (c.z (c.φ k)) → P (c.φ k) (c.z (c.φ k))) :
    ∀ᶠ k in atTop, ∀ z, Marked A E rev z → P k z := by
  filter_upwards [A.signed_tail m n E _ _ _ _ (fun k z => Marked A E rev z → P k z) pass]
    with k ok z h
  exact ok z h.1 h

theorem not_near (rev : Bool)
    (c : A.Cluster m n E (if rev then -1 else 1) (if rev then 1 else -1))
    (ei : c.i = (if rev then 4 else 0)) (ej : c.j = (if rev then 5 else 1))
    (ht : c.lateTrim) (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (no : ¬ Minor.HasCertificate K) :
    ∀ᶠ k in atTop, ¬ Marked A E rev (c.z (c.φ k)) := by
  filter_upwards [c.late_arm ht rev pen no E] with k bound h
  have signs (v) (s : c.Reads rev v) :
      TestSigns false (fun t => E.H (K.curve t)) E.d v := by
    unfold Cluster.Reads at s
    rw [ei,ej] at s
    have sg : (∃ᶠ x in 𝓝 (v 1), 0 < (1 * (-1)) * (E.H (K.curve x) - E.d)) ∧
        (∃ᶠ x in 𝓝 (v 0), 0 < (-1 * (-1)) * (E.H (K.curve x) - E.d)) := by
      cases rev <;> exact s
    exact Or.inl ⟨by simpa using sg.1,Or.inl (by simpa using sg.2)⟩
  let t := A.clock6 (c.z (c.φ k))
  have bad := bound false signs
  obtain ⟨s,hs,up⟩ := h.2.1
  apply up.not_ge (bad s _)
  cases rev
  · change s ∈ uIoo (t 2 + 0) (t 3 + 0)
    rw [add_zero,add_zero]; exact hs
  change s ∈ uIoo (t 5 + 0) (t 4 + 0)
  rw [add_zero,add_zero]; exact hs

end
end Tame.Ray.Box.Common

end
