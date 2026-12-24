module

public import FullArcMarked
public import CommonNarrow
public import SweepTripleRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool}

structure Stage (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    {m k : ℕ} (z : (A.test m 0 k).S) (v : Fin 5 → ℝ) : Prop where
  marked : Marked A E rev z
  far : A.mark z (!rev) < A.mark z rev
  precise : accurate A m 0 k
  gap : |A.clock6 z 1 - A.clock6 z 0| < A.p m
  near : dist v (projected rev (A.clock6 z)) < A.p m
  front : v 0 = projected rev (A.clock6 z) 0
  last : v 4 = projected rev (A.clock6 z) 4
  rebuilt : ScaleArray.Cluster.Rebuilt (K := K) E (!rev) v
  rear : K.curve (v 3) ∈ A.J
  safe : K.curve (projected rev (A.clock6 z) 3) ∉ K.activeImage A.P →
    K.curve (v 3) ∉ K.activeImage A.P
  narrow : Triangle.Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2))
    (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound m)

structure Track (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (m k : ℕ → ℕ) (z : ∀ i, (A.test (m i) 0 (k i)).S)
    (x : ℕ → Fin 5 → ℝ) (q : Fin 6 → ℝ) : Prop where
  mono : StrictMono m
  stage : ∀ i, Stage A E rev (z i) (x i)
  clock : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)
  blue : q 4 < q 5

theorem track_of_marks (same : A.I = A.J) (no : ¬ Minor.HasCertificate K)
    {a b : ℝ} (full : FullArc K A.P A.I E a b)
    (both : ∀ r, ArmEnd K E.H E.d A.I r)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) :
    ∃ (m k : ℕ → ℕ) (rev : Bool) (z : ∀ i, (A.test (m i) 0 (k i)).S)
      (x : ℕ → Fin 5 → ℝ) (q : Fin 6 → ℝ),
      Track A E rev m k z x q := by
  obtain ⟨ε,he,late⟩ := A.control.blue_margin
  have many : ∃ᶠ m in atTop, ∃ rev : Bool, ∃ (k : ℕ) (z : (A.test m 0 k).S) (x : Fin 5 → ℝ),
      Stage A E rev z x ∧ ε ≤ A.clock6 z 5 - A.clock6 z 4 := by
    apply Eventually.frequently
    filter_upwards [A.separate,A.ready] with m trim ready
    have pos := (A.sizes m 0).1
    obtain ⟨k,pass,recov,acc,gap⟩ :=
      ((trim 0).and ((far_narrow ready no 0 E pos).and
        ((row_accurate A m 0).and (A.gap_zero m 0 _ pos)))).exists
    obtain ⟨rev,z,h⟩ := marked_test same full both only pass
    obtain ⟨lt,v,near,front,last,reb,_,rear,safe,bd⟩ := recov rev z h
    have d := late _ z
    refine ⟨rev,k,z,v,⟨h,lt,acc,?_,near,front,last,reb,rear,safe,bd⟩,d⟩
    let D := A.test m 0 k
    change |z.val.1.1.1.val + (Split.offset D.hw D.hs z.val.1 false).val -
      z.val.1.1.1.val| < A.p m
    rw [add_sub_cancel_left,abs_of_nonneg (Split.offset D.hw D.hs z.val.1 false).property.1]
    exact gap z
  obtain ⟨rev,sub⟩ := frequently_exists.mp many
  obtain ⟨m,mono,ok⟩ := extraction_of_frequently_atTop sub
  choose k z x stage using ok
  have bound (i : ℕ) := A.clock_bounds (z i)
  obtain ⟨q,_,ψ,mon,cv⟩ := isCompact_Icc.tendsto_subseq bound
  have gap : ε ≤ q 5 - q 4 := by
    apply ge_of_tendsto' ((tendsto_pi_nhds.mp cv 5).sub (tendsto_pi_nhds.mp cv 4))
    exact fun i => (stage _).2
  exact ⟨m ∘ ψ,k ∘ ψ,rev,fun i => z (ψ i),x ∘ ψ,q,
    mono.comp mon,fun i => (stage _).1,cv,sub_pos.mp (he.trans_le gap)⟩

end
end Tame.Ray.Box.Common

end
