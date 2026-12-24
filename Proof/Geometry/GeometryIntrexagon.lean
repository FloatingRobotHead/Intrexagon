module

public import StrongSeries
public import StrongUnremoved
public import OpposingFinish
public import EqualSignsPatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Ray Ray.Box Ray.Split Ray.Box.ScaleArray

set_option maxHeartbeats 1800000 in
theorem certificate_of_hits {K : Knot} (hits : ManyHits K (Option Bool)) : Minor.HasCertificate K := by
  by_contra no
  obtain ⟨H,a,pos,small,ha,go⟩ :=
    fixed_series_spaced hits no (no_openPairs_continuous no)
  obtain ⟨q,p,μ,κ,safe,params,p0,μ0,ks,ms,ratios⟩ := triple_shapes_spaced ha
  obtain ⟨R,c,adj,periodic,spacing,model⟩ :=
    go (tripleLevels H) (array_injective pos) (array_inside pos)
      q safe (fun i => tripleLevels H i false) (fun i => (array_inside pos i false).1)
      (FlatLimit.exclusions K) (FlatLimit.countable_exclusions K)
  have bounds (m n : ℕ) : 0 < p m ∧ p m < 1/2 ∧ 0 < μ m n ∧ 2*μ m n < p m ∧
      0 < κ m n ∧ κ m n ≤ (μ m n)^2 ∧ μ m n ≤ (p m)^2 := by
    obtain ⟨hp,hm,hk⟩ := params m n 0
    have ok := safe (cell m n 0)
    unfold Shape.Safe at ok
    rw [hp,hm,hk] at ok
    exact ⟨ok.1.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1.1,ks m n,ms m n⟩
  have classify (P I J b) (pin : PinnedCone (tripleLevels H) R P I J b) :
      I = J ∧ ∃ E : PlaneEquation P, ArmEnd K E.H E.d I false ∧ ArmEnd K (-E.H) (-E.d) I true := by
    let A : ScaleArray K (FlatLimit.exclusions K) :=
      ⟨H,pos,small,R,P,I,J,b,c,pin,p,μ,κ,fun m n k => by
        obtain ⟨hp,hm,hk⟩ := model (cell m n k)
        obtain ⟨ep,em,ek⟩ := params m n k
        exact ⟨hp.trans ep,hm.trans em,(congrArg Subtype.val hk).trans ek⟩,
        bounds,p0,μ0,fun m n _ he => c.short_front pos small m n he,
        pin.trim c pos small,pin.signs c.toSeries⟩
    have seam : A.Seamed := fun m n k => periodic (cell m n k)
    have splice : A.Spliced := spliced_of_spacing seam (fun m n k => spacing (cell m n k))
    have same : A.I = A.J := ScaleArray.same_of_failure seam splice ratios (Set.Subset.refl _) no
    exact ⟨same,Common.opposing_of_failure same no⟩
  apply c.toSeries.obstruction (array_tiny pos) adj (fun _ _ _ _ pin => (classify _ _ _ _ pin).1)
  intro P I b pin
  obtain ⟨E,ini,term⟩ := (classify _ _ _ _ pin).2
  obtain ⟨δ,pδ,arcs⟩ := c.toSeries.arcs pin.listed pin.left pin.right
  refine ⟨δ,pδ,?_⟩
  intro m low O op sub
  apply (R m).remove (c.marked m) (periodic m) pin.listed pin.left E ini term _ op sub
  intro z hz
  exact ⟨arcs m low z ⟨hz 0,hz 1,hz 2,hz 3⟩,
    (c.marked m).all_on pin.listed z (fun i => pin.left.on_plane (hz i))⟩

end Tame

end
