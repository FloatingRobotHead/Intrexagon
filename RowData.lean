module

public import ScaleArray
public import ShapeBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

abbrev test (m n k : ℕ) := A.R (cell m n k)

def clock6 {m n k : ℕ} (z : (A.test m n k).S) :=
  timesOf (A.test m n k).hw (A.test m n k).hs z.val

def factor (t : Fin 6 → ℝ) (r : ℝ) :=
  1 + r / max (A.R 0).c ‖K.curve (t 3) - K.curve (t 0)‖

def mark {m n k : ℕ} (z : (A.test m n k).S) (i : Bool) :=
  (A.test m n k).value i z.val

def Signed {m n k : ℕ} (E : PlaneEquation A.P) (a other : ℝ) (i j : Fin 6)
    (z : (A.test m n k).S) : Prop :=
  (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) ∧
    i < j ∧ (A.test m n k).side E.H E.d z.val i (a * Model.orient i) ∧
    (A.test m n k).side E.H E.d z.val j (other * Model.orient j)

structure Cluster (m n : ℕ) (E : PlaneEquation A.P) (a other : ℝ) where
  z : ∀ k, (A.test m n k).S
  φ : ℕ → ℕ
  mono : StrictMono φ
  i : Fin 6
  j : Fin 6
  signed : ∀ k, A.Signed E a other i j (z (φ k))
  y : TestPoint (A.R 0).τ
  limit : Tendsto (fun k => physicalTest A.control.toSeries (cell m n (φ k)) (z (φ k))) atTop (𝓝 y)
  l : LineParam
  front : (y.1.2 false).val = 0
  rear : (y.1.2 true).val ∈ Ioo (0:ℝ) 1
  W : vertices K 0 y.1 2 ∈ through K l
  Z : vertices K 0 y.1 3 ∈ through K l
  boundary : (∀ u, vertices K 0 y.1 u ∈ through K l) → Rear.BoundaryStraddling K L y.1 l

namespace Cluster
variable {A : ScaleArray K L} {m n : ℕ} {E : PlaneEquation A.P} {a b : ℝ}
    (c : A.Cluster m n E a b)

abbrev x := c.y.1
def t := physicalTimes c.y
def r (i : Bool) := if i then c.y.2.2.2.2 else c.y.2.2.2.1

theorem ct : Tendsto (fun k => A.clock6 (c.z (c.φ k))) atTop (𝓝 c.t) := by
  have h : Continuous (physicalTimes (τ := (A.R 0).τ)) := by
    apply continuous_pi
    intro i
    unfold physicalTimes
    apply six_time_cont continuous_fst.fst continuous_snd.fst continuous_snd.snd.fst _ _ i
    all_goals exact ((continuous_apply _).comp continuous_fst.snd).subtype_val
  exact ((h.tendsto c.y).comp c.limit).congr'
    (Eventually.of_forall fun i => physical_times A.control.toSeries (cell m n (c.φ i)) (c.z (c.φ i)))

theorem cr (u : Bool) : Tendsto (fun k => A.mark (c.z (c.φ k)) u) atTop (𝓝 (c.r u)) := by
  cases u
  · exact c.limit.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  exact c.limit.snd_nhds.snd_nhds.snd_nhds.snd_nhds

end Cluster

end
end Tame.Ray.Box.ScaleArray

end
