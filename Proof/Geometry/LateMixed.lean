module

public import LateArm
public import SignedSamples
public import ArmUnique
public import ArmBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} {rev : Bool}

variable (A) in
structure MixedEnds (E : PlaneEquation A.P) (rev : Bool) : Prop where
  distinct : A.I ≠ A.J
  initial : ArmEnd K (-E.H) (-E.d) A.I (!rev)
  initial_only : ¬ ArmEnd K E.H E.d A.I (!rev)
  other : ArmEnd K E.H E.d A.I rev
  final : ∀ r, ArmEnd K E.H E.d A.J r
  final_only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.J r
  near_J : ∀ t, K.curve t ∈ A.J → ∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s)

structure LateMixed (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (u : ℝ) (q : Fin 5 → ℝ) : Prop where
  first : K.curve (q 0) ∈ A.I
  last : K.curve (q 2) ∈ A.J
  turn : ArmTurn rev q
  before : 0 < u → ∀ x ∈ uIoo (q 0) (q 1), E.H (K.curve x) ≤ E.d
  after : u < 0 → ∀ x ∈ uIoo (q 1) (q 2), E.d ≤ E.H (K.curve x)

namespace ScaleArray.Cluster
variable (c : A.Cluster m n E a other)

theorem actual_ends (rev : Bool) (k : ℕ) :
    K.curve (c.actualFive rev k 0) ∈ A.I ∧ K.curve (c.actualFive rev k 2) ∈ A.J := by
  obtain ⟨ha,hu,hf,hg⟩ := A.pin.ends _ _ (c.signed k).1
  unfold actualFive
  rw [curve_fiveTimes,curve_fiveTimes]
  have e : fiveIdx rev 0 = 0 := by cases rev <;> rfl
  rw [e, Function.comp_apply, fiveProjection]
  constructor
  · split
    · exact hu
    · exact ha
  · cases rev
    · exact hf
    · exact hg

theorem late_mixed (no : ¬ Minor.HasCertificate K)
    (ht : c.lateTrim) (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (zero : firstLabel rev c.i c.j = 0) (one : (if rev then a else other) = 1) :
    ∀ᶠ k in atTop, LateMixed A E rev (if rev then other else a) (c.actualFive rev k) := by
  have s := c.sample rev ht pen
  rw [zero,one] at s
  filter_upwards [(c.actual_conv rev).eventually (c.in_order rev),c.late_arm ht rev pen no E,
    c.late_arm ht rev pen no E.flip] with k ord bound flip
  obtain ⟨l,r⟩ := c.actual_ends rev k
  have contacts (v) (reads : c.Reads rev v) :
      (∃ᶠ x in 𝓝 (v 1), 0 < -(if rev then other else a) * (E.H (K.curve x) - E.d)) ∧
      Partner true (fun x => E.H (K.curve x)) E.d (v 0) (v 2) (v 3) (v 4) := by
    simp only [Reads,zero,one,one_mul] at reads
    exact ⟨by simpa [slot,Model.orient] using reads.1,
      axis_partner (p := v) (K := K) (H := E.H) (d := E.d) s.lt reads.2 _ rfl⟩
  refine ⟨l,r,ArmTurn.of_order ord,fun pos => bound true ?_,?_⟩
  · intro v reads
    obtain ⟨leave,pair⟩ := contacts v reads
    exact Or.inl ⟨leave.mono fun _ h => sub_neg.mp (neg_of_mul_pos_right h (neg_nonpos.mpr pos.le)),pair⟩
  intro neg x hx
  apply neg_le_neg_iff.mp
  refine flip false ?_ x hx
  intro v reads
  obtain ⟨leave,pair⟩ := contacts v reads
  have pos := leave.mono fun _ h => sub_pos.mp (pos_of_mul_pos_right h (neg_nonneg.mpr neg.le))
  refine Or.inl ⟨pos.mono (fun y hy => neg_lt_neg hy),?_⟩
  simpa [Partner,PlaneEquation.flip] using pair

end ScaleArray.Cluster
end
end Tame.Ray.Box

end
