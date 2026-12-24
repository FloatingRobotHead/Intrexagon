module

public import LateMarkerClock
public import MovingMarker

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def Keeps (rev : Bool) (v q : Fin 5 → ℝ) : Prop :=
  v (slot (readLabel rev c.i)) = q (slot (readLabel rev c.i)) ∧
  v (slot (readLabel rev c.j)) = q (slot (readLabel rev c.j))

def Rebuilt {P : Set Space} (E : PlaneEquation P) (rev : Bool) (v : Fin 5 → ℝ) : Prop :=
  InOrder rev v ∧ (∀ b, E.H (K.curve (v b)) = E.d) ∧
    ∀ M, E.H M ≠ E.d → StrictAt (K.curve ∘ v) M

theorem in_order (rev : Bool) :
    ∀ᶠ v in 𝓝 (fiveTimes c.t rev), InOrder rev v :=
  (fiveTimes_order c.order rev).stable

theorem selected_distinct (ht : c.lateTrim) (rev : Bool) :
    slot (readLabel rev c.i) ≠ slot (readLabel rev c.j) := by
  have h := slot_ne (c.labels ht rev).1 (c.labels ht rev).2.1
  cases rev
  · exact h
  · exact h.symm

theorem narrow_fixed {B₀ : ℝ} (ht : c.lateTrim) (rev : Bool)
    (pen : Narrow (K.curve (fiveTimes c.t rev 0)) (K.curve (fiveTimes c.t rev 1)) (K.curve (fiveTimes c.t rev 2)) (K.curve (fiveTimes c.t rev 3)) (K.curve (fiveTimes c.t rev 4)) B₀)
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 (fiveTimes c.t rev)) :
    ∀ᶠ k in atTop, ∃ v ∈ U, c.Keeps rev v (c.actualFive rev k) ∧
      Rebuilt (K := K) E rev v ∧ Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) B₀ := by
  let M := K.curve (c.t 0) + E.n
  have first : E.H (K.curve (c.t 0)) = E.d := by
    have h := c.on_plane 0
    rw [E.plane] at h
    exact h
  have off : E.H M ≠ E.d := by
    simp [M,first,E.normalized]
  have ap := c.narrow_approx E.plane off pen (fiveOrder c.order rev)
    (c.selected_distinct ht rev) (read_curve K c.t c.collapse rev c.i)
      (read_curve K c.t c.collapse rev c.j)
  have nh := inter_mem hu (c.in_order rev)
  obtain ⟨v,vin,vi,vj,plane,strict⟩ := ap _ (interior_mem_nhds.mpr nh)
  have near := strict.replace_two vin vi vj plane off
  filter_upwards [(c.actual_conv rev).eventually near] with k fit
  obtain ⟨w,⟨wu,ord⟩,wi,wj,pl,st⟩ := fit (c.actual_plane E rev k _) (c.actual_plane E rev k _)
  exact ⟨w,wu,⟨wi,wj⟩,⟨ord,pl,fun _ outside => st.strict.new_marker pl outside⟩,st.1⟩

end
end Tame.Ray.Box.ScaleArray.Cluster

end
