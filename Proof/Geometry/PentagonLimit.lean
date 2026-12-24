module

public import RowBounds
public import SweepTripleSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem time_limit (i : Fin 6) :
    Tendsto (fun k => A.clock6 (c.z (c.φ k)) i) atTop (𝓝 (c.t i)) :=
  tendsto_pi_nhds.mp c.ct i

theorem collapse : c.t 1 = c.t 0 := by
  change c.x.1.1.val + (c.x.2 false).val = c.x.1.1.val
  rw [show (c.x.2 false).val = 0 from c.front,add_zero]

theorem rear_gap : c.t 4 - c.t 3 = (c.x.2 true).val :=
  add_sub_cancel_left _ _

theorem on_plane (j : Fin 6) : K.curve (c.t j) ∈ A.P := by
  apply (listed_closed A.pin.listed).mem_of_tendsto
    ((K.continuous.tendsto _).comp (c.time_limit j))
  exact Eventually.of_forall fun k =>
    ((A.pin.universal (cell m n (c.φ k)) E).1 (c.z (c.φ k)) (c.signed k).1).1 j

private theorem gaps {D : ConeTest K} (reg : D.Regular) (z : D.S) :
    let t := timesOf D.hw D.hs z.val
    D.σ ≤ t 2 - t 0 ∧ D.σ ≤ t 3 - t 2 ∧ D.σ ≤ t 0 + 1 - t 5 := by
  have r := reg.real _ z.property
  obtain ⟨h₁,h₂,_,h₄⟩ := r.gaps
  dsimp [timesOf,orderedTimes,six]
  rw [add_sub_cancel_left,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  exact ⟨h₁,h₂,h₄⟩

theorem order :
    c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧
      c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1 := by
  have g (k : ℕ) :
      let t := A.clock6 (c.z (c.φ k))
      (A.R 0).σ ≤ t 2 - t 0 ∧ (A.R 0).σ ≤ t 3 - t 2 ∧
        (A.R 0).σ ≤ t 0 + 1 - t 5 := by
    rw [← (A.control.common (cell m n (c.φ k))).2.1]
    exact gaps (A.control.marked _).reg (c.z (c.φ k))
  have hs := A.control.pos.2.1
  refine ⟨sub_pos.mp (hs.trans_le ?_),sub_pos.mp (hs.trans_le ?_),
    sub_pos.mp (c.rear_gap.symm ▸ c.rear.1),?_,sub_pos.mp (hs.trans_le ?_)⟩
  · exact ge_of_tendsto' ((c.time_limit 2).sub (c.time_limit 0)) fun k => (g k).1
  · exact ge_of_tendsto' ((c.time_limit 3).sub (c.time_limit 2)) fun k => (g k).2.1
  · obtain ⟨ε,he,late⟩ := A.control.blue_margin
    exact sub_pos.mp (he.trans_le (ge_of_tendsto' ((c.time_limit 5).sub (c.time_limit 4))
      fun k => late _ (c.z (c.φ k))))
  · exact ge_of_tendsto' (((c.time_limit 0).add tendsto_const_nhds).sub (c.time_limit 5))
      fun k => (g k).2.2

end
end Tame.Ray.Box.ScaleArray.Cluster

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem frame_points (j : Fin 4) : vertices K 0 c.x j = K.curve (c.t (frameIndex j)) := by
  have e (i) : (c.x.2 i).val = gap 0 c.x i := by simp [gap]
  exact (frame_at_gaps K c.x c.y.2.1 c.y.2.2.1 _ _ (e false) (e true) j).symm

theorem line_cases :
    (K.curve (c.t 0) ∈ through K c.l ∧ Rear.BoundaryStraddling K L c.x c.l) ∨
    (K.curve (c.t 4) ≠ K.curve (c.t 3) ∧
      K.curve (c.t 0) ∉ axisLine (K.curve (c.t 3)) (K.curve (c.t 4) - K.curve (c.t 3)) ∧
      K.curve (c.t 0) ∉ axisLine (K.curve (c.t 4)) (K.curve (c.t 3) - K.curve (c.t 4))) := by
  by_cases h : K.curve (c.t 0) ∈ through K c.l
  · refine Or.inl ⟨h,c.boundary ?_⟩
    intro j
    fin_cases j
    · rw [c.frame_points]
      exact h
    · rw [c.frame_points]
      change K.curve (c.t 1) ∈ through K c.l
      rw [c.collapse]
      exact h
    · exact c.W
    · exact c.Z
  obtain ⟨h02,h23,h34,h45,h50⟩ := c.order
  have ne := knot_distinct K h34 ((h45.trans h50).trans
    (add_lt_add_left (h02.trans h23) _))
  have w : K.curve (c.t 3) ∈ through K c.l := (c.frame_points 2) ▸ c.W
  have z : K.curve (c.t 4) ∈ through K c.l := (c.frame_points 3) ▸ c.Z
  refine Or.inr ⟨ne.symm,?_,?_⟩
  · rw [chord_line (A := K.curve c.l.1) (V := c.l.2) w z ne]
    exact h
  · rw [chord_line (A := K.curve c.l.1) (V := c.l.2) z w ne.symm]
    exact h

end
end Tame.Ray.Box.ScaleArray.Cluster

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}

theorem moved_hit (A : ScaleArray K L) {k : ℕ} (z : (A.test m n k).S) (b : Bool) :
    K.curve (A.clock6 z (if b then 5 else 2)) = moved K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n) b
      (A.clock6 z 1 - A.clock6 z 0,(A.test m n k).E b z.val.1 (A.mark z b))
      (A.clock6 z,A.mark z b) := by
  have fit := ((A.control.marked (cell m n k)).reg.real _ z.property).fit
  obtain ⟨hp,hμ,hκ⟩ := A.params m n k
  rw [← (A.control.common (cell m n k)).2.2.2.1,← hp,← hμ,← hκ]
  cases b
  · simp only [moved,add_sub_cancel,Split.sample,Bool.false_eq_true,↓reduceIte,model_red]
    exact fit.red.symm
  · simp only [moved,add_sub_cancel,Split.sample,↓reduceIte,model_blue]
    exact fit.blue.symm

namespace Cluster
variable {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

private theorem error_limit (i : Bool) :
    Tendsto (fun k => (A.test m n (c.φ k)).E i (c.z (c.φ k)).val.1
      (A.mark (c.z (c.φ k)) i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [c.mono.tendsto_atTop.eventually (A.errors_zero m n he)] with k hk
  rw [dist_zero_right]
  exact hk i _ _ ((A.test m n (c.φ k)).stationOf i (c.z (c.φ k))).property

private theorem contact (i : Bool) :
    K.curve (c.t (if i then 5 else 2)) =
      ideal (K.curve (c.t 0)) (K.curve (c.t 3)) (K.curve (c.t 4)) i (A.p m) (A.μ m n)
        (A.factor c.t (c.r i)) := by
  have gap := (c.time_limit 1).sub (c.time_limit 0)
  rw [c.collapse,sub_self] at gap
  have lim := ((moved_cont K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n) i (A.R 0).hc).tendsto _).comp
    ((gap.prodMk_nhds (c.error_limit i)).prodMk_nhds (c.ct.prodMk_nhds (c.cr i)))
  exact (tendsto_nhds_unique
    (((K.continuous.tendsto _).comp (c.time_limit (if i then 5 else 2))).congr
      (fun j => A.moved_hit (c.z (c.φ j)) i)) lim).trans (Sweep.collapsed K _ _ _ _ i c.t (c.r i))

theorem red :
    K.curve (c.t 2) = K.curve (c.t 0) + A.factor c.t (c.r false) •
      ((1 - A.p m) • K.curve (c.t 3) + A.p m • K.curve (c.t 4) - K.curve (c.t 0)) +
      Model.ξ (A.μ m n) (A.factor c.t (c.r false)) • (K.curve (c.t 4) - K.curve (c.t 3)) := by
  simpa only [ideal,outer,transverse,Bool.false_eq_true,↓reduceIte,smul_neg,sub_neg_eq_add]
    using! c.contact false

theorem blue :
    K.curve (c.t 5) = K.curve (c.t 0) + A.factor c.t (c.r true) •
      ((1 - A.p m) • K.curve (c.t 3) + A.p m • K.curve (c.t 4) - K.curve (c.t 0)) -
      Model.ξ (A.μ m n) (A.factor c.t (c.r true)) • (K.curve (c.t 4) - K.curve (c.t 3)) := by
  exact c.contact true

end Cluster
end
end Tame.Ray.Box.ScaleArray

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem clock_bounds {m n k : ℕ} (z : (A.test m n k).S) :
    A.clock6 z ∈ Icc (0 : Fin 6 → ℝ) (fun _ => 3) := by
  have fit := ((A.control.marked _).reg.real _ z.property).fit
  have start : A.clock6 z 0 ∈ Icc (0:ℝ) 1 := z.val.1.1.1.property
  have last : A.clock6 z 5 ≤ 3 := fit.width.le.trans
    ((add_le_add_left start.2 1).trans (by norm_num))
  exact ⟨fun i => start.1.trans (fit.order.monotone (Fin.zero_le i)),
    fun i => (fit.order.monotone (Fin.le_last i)).trans last⟩

theorem subcluster (m n : ℕ) (E : PlaneEquation A.P) (i j : Fin 6) (a b : ℝ)
    (P : ∀ k, (A.test m n k).S → Prop)
    (many : ∃ᶠ k in atTop, ∃ z : (A.test m n k).S, A.Signed E a b i j z ∧ P k z) :
    ∃ c : A.Cluster m n E a b, c.i = i ∧ c.j = j ∧ ∀ k, P (c.φ k) (c.z (c.φ k)) := by
  classical
  let : ∀ k, Nonempty (A.test m n k).S := fun k => by
    obtain ⟨z,_⟩ := A.both (cell m n k) E 1 one_ne_zero
    exact ⟨z⟩
  let z (k) := Classical.epsilon fun w : (A.test m n k).S => A.Signed E a b i j w ∧ P k w
  obtain ⟨f,mono,ok⟩ := extraction_of_frequently_atTop many
  obtain ⟨φ,y,l,sφ,cv,front,rear,W,Z,boundary⟩ := A.control.array_limit A.pos A.small
    m (fun j => Nat.pair n (f j))
    (tendsto_atTop_mono (fun j => Nat.right_le_pair n (f j)) mono.tendsto_atTop)
    (fun k => z (f k))
  have keep (k) : A.Signed E a b i j (z (f k)) ∧ P (f k) (z (f k)) :=
    Classical.epsilon_spec (ok k)
  exact ⟨⟨z,f ∘ φ,mono.comp sφ,i,j,fun k => (keep (φ k)).1,y,cv,l,
    front,rear,W,Z,boundary⟩,rfl,rfl,fun k => (keep (φ k)).2⟩

end
end Tame.Ray.Box.ScaleArray

namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

theorem side_active {K : Knot} {P : Set Space} (hp : IsClosed P) (E : PlaneEquation P)
    {s t : ℝ} (on : K.curve t ∈ P)
    (sign : Displacement.upAt (fun u => s * (E.H (K.curve u) - E.d)) t) :
    K.curve t ∈ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp]
  refine ⟨on,?_⟩
  intro h
  obtain ⟨v,hv,gt⟩ := mem_closure_iff.mp sign _ isOpen_interior h
  have inside : K.curve v ∈ P := (interior_subset (s := K.curve ⁻¹' P)) hv
  rw [E.plane] at inside
  change 0 < s * (E.H (K.curve v) - E.d) at gt
  simp only [show E.H (K.curve v) = E.d from inside, sub_self, mul_zero,lt_self_iff_false] at gt

theorem SparseSix.excludes {K : Knot} {t : Fin 6 → ℝ} {P : Set Space}
    (sp : SparseSix K t P) {i j : Fin 6} (distinct : i ≠ j)
    (ai : K.curve (t (modelToCyclic i)) ∈ K.activeImage P)
    (aj : K.curve (t (modelToCyclic j)) ∈ K.activeImage P)
    (u : Fin 6) (hi : u ≠ modelToCyclic i) (hj : u ≠ modelToCyclic j) :
    K.curve (t u) ∉ K.activeImage P := by
  obtain ⟨_,_,_,cover⟩ := sp
  obtain ⟨l,rfl⟩ := Finite.surjective_of_injective modelToCyclic_injective u
  intro act
  have left := cover i ai
  have right := cover j aj
  have other := cover l act
  grind only

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem active_pair (k : ℕ) :
    K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic c.i)) ∈ K.activeImage A.P ∧
    K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic c.j)) ∈ K.activeImage A.P := by
  obtain ⟨inside,_,si,sj⟩ := c.signed k
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  exact ⟨side_active E.closed E (on _) si,side_active E.closed E (on _) sj⟩

theorem other_interior (k : ℕ) (u : Fin 6) (hi : u ≠ modelToCyclic c.i)
    (hj : u ≠ modelToCyclic c.j) {t : ℝ}
    (eq : K.curve t = K.curve (A.clock6 (c.z (c.φ k)) u)) :
    t ∈ interior (K.curve ⁻¹' A.P) := by
  obtain ⟨on,sp⟩ := (A.pin.universal _ E).1 (c.z (c.φ k)) (c.signed k).1
  obtain ⟨si,sj⟩ := c.active_pair k
  apply flat_of_inactive E.closed
  · rw [eq]; exact on _
  rw [eq]
  exact sp.excludes (c.signed k).2.1.ne si sj u hi hj

open Model

def exception : Prop :=
  K.curve (c.t 0) ∈ through K c.l ∧ Rear.BoundaryStraddling K L c.x c.l

theorem limiting_signs :
    c.i < c.j ∧
    Displacement.upAt (fun t => (a * orient c.i) * (E.H (K.curve t) - E.d))
      (c.t (modelToCyclic c.i)) ∧
    Displacement.upAt (fun t => (other * orient c.j) * (E.H (K.curve t) - E.d))
      (c.t (modelToCyclic c.j)) :=
  ⟨(c.signed 0).2.1,
    isClosed_closure.mem_of_tendsto (c.time_limit _) (Eventually.of_forall fun k => (c.signed k).2.2.1),
    isClosed_closure.mem_of_tendsto (c.time_limit _) (Eventually.of_forall fun k => (c.signed k).2.2.2)⟩

end ScaleArray.Cluster
end
end Tame.Ray.Box

end
