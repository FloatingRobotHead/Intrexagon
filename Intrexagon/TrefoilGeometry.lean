import Init
import Intrexagon.Foundations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-! ## Tame.Statement -/
section

/-!
# The tame intrexagon problem

The time and space models, ambient isotopy, round circle, edge interpolation and
two torus trefoils follow Trefoil/Statement.lean in the analytic Fixed_Return
project. Here the parametrized knot is only continuous. Tameness is a separate
existence statement about an ambient homeomorphism. It gives no regularity
of the parametrization or geometrical control of the inscribed chords.
-/
namespace Tame
open Set
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Time := Icc (0 : ℝ) 1
abbrev EdgeTime := Ico (0 : ℝ) 1

/-- A continuous embedding of the parameter circle written using its period-one lift. -/
structure Knot where
  curve : ℝ → Space
  periodic : Function.Periodic curve 1
  continuous : Continuous curve
  embedded : Set.InjOn curve (Ico 0 1)

def AmbientIsotopic (S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H ⟨0, by constructor <;> norm_num⟩ x = x) ∧
    (H ⟨1, by constructor <;> norm_num⟩) '' S = T

def roundCircle : Set Space :=
  range (fun t : ℝ => !₂[Real.cos t, Real.sin t, (0:ℝ)])

def torusTrefoil (mirror : Bool) : Set Space :=
  range (fun t : ℝ => !₂[(2+Real.cos (3*t))*Real.cos (2*t),
    (2+Real.cos (3*t))*Real.sin (2*t),
    if mirror then -(Real.sin (3*t)) else Real.sin (3*t)])

def IsUnknot (S : Set Space) : Prop := AmbientIsotopic S roundCircle

def edge (p q : Space) (s : ℝ) := (1-s) • p + s • q

/-- Half-open edges assign every vertex to a unique outgoing edge. -/
def polygonMap {n : ℕ} [NeZero n] (v : Fin n → Space) (a : Fin n × EdgeTime) : Space :=
  edge (v a.1) (v (a.1+1)) a.2

def IsTame (K : Knot) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 3) → Space) (H : Space ≃ₜ Space),
    Function.Injective (polygonMap v) ∧ H '' range K.curve = range (polygonMap v)

def TrefoilHexagon (v : Fin 6 → Space) : Prop :=
  Function.Injective (polygonMap v) ∧
  ∃ m : Bool, AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)

def HasTrefoilHexagon (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ TrefoilHexagon (K.curve ∘ t)

/-- Target of the formalization. Defining this proposition does not prove it. -/
def MainClaim : Prop :=
  ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) → HasTrefoilHexagon K

theorem edge_zero (p q : Space) : edge p q 0 = p := by simp [edge]
theorem edge_one (p q : Space) : edge p q 1 = q := by simp [edge]

theorem polygonMap_vertices {n : ℕ} [NeZero n] (v : Fin n → Space) (i : Fin n) :
    polygonMap v (i, ⟨0, by constructor <;> norm_num⟩) = v i :=
  edge_zero _ _

theorem vertices_distinct {n : ℕ} [NeZero n] {v : Fin n → Space}
    (h : Function.Injective (polygonMap v)) : Function.Injective v := by
  intro i j hij
  have e := h ((polygonMap_vertices v i).trans (hij.trans (polygonMap_vertices v j).symm))
  exact congrArg Prod.fst e

/-- A specification check with closed edges and explicit distinctness. -/
theorem polygon_trace {n : ℕ} [NeZero n] (v : Fin n → Space) :
    range (polygonMap v) = ⋃ i, edge (v i) (v (i + 1)) '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨i, s⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, s, ⟨s.property.1, s.property.2.le⟩, rfl⟩
  · intro h
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp h
    rcases hs.2.eq_or_lt with e|e
    · subst s
      rw [edge_one]
      exact ⟨_, polygonMap_vertices v (i + 1)⟩
    · exact ⟨(i, ⟨s, hs.1, e⟩), rfl⟩

theorem HasTrefoilHexagon.unpack {K : Knot} (h : HasTrefoilHexagon K) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K.curve ∘ t) ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (K.curve (t i)) (K.curve (t (i + 1))) '' Icc 0 1) (torusTrefoil m) := by
  obtain ⟨t, ht, hmem, he, m, hm⟩ := h
  rw [polygon_trace] at hm
  exact ⟨t, ht, hmem, vertices_distinct he, he, m, hm⟩

end
end Tame
end

/-! ## Intrexagon.Minor -/
section

/-!
# A strict minor test for a hexagon

Rows are allowed to be arbitrary homogeneous representatives. The sign
test is open and is insensitive to the common orientation of a frame.
We use only eleven of the fifteen minors.
-/
namespace Tame.Minor
open Set Filter Topology Matrix Module
noncomputable section

abbrev Row := Fin 4 → ℝ
abbrev Rows := Fin 6 → Row
abbrev Square := Matrix (Fin 4) (Fin 4) ℝ

def frame (R : Rows) (i j k l : Fin 6) : Square := Matrix.of ![R i,R j,R k,R l]

def m (R : Rows) (i j k l : Fin 6) := (frame R i j k l).det
def base (R : Rows) := m R 1 3 4 5

structure Test (R : Rows) : Prop where
  independent : base R ≠ 0
  e : 0 < base R * (-m R 0 3 4 5)
  f : 0 < base R * m R 0 1 3 5
  h : 0 < base R * (-m R 0 1 4 5)
  L : 0 < base R * m R 0 1 3 4
  s : 0 < base R * (-m R 2 3 4 5)
  t : 0 < base R * (-m R 1 2 3 5)
  q : 0 < base R * m R 1 2 4 5
  r : 0 < base R * m R 1 2 3 4
  st : 0 < base R * (-m R 0 2 3 5)
  tq : 0 < base R * (-m R 0 1 2 5)

theorem cont_m (i j k l : Fin 6) : Continuous (fun R => m R i j k l) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  fin_cases a
  · exact (continuous_apply b).comp (continuous_apply i)
  · exact (continuous_apply b).comp (continuous_apply j)
  · exact (continuous_apply b).comp (continuous_apply k)
  · exact (continuous_apply b).comp (continuous_apply l)

theorem cont_base : Continuous base := cont_m 1 3 4 5

theorem Test.stable {R : Rows} (u : Test R) : ∀ᶠ S in 𝓝 R, Test S := by
  have p {g : Rows → ℝ} (c : Continuous g) (h : 0 < g R) : ∀ᶠ S in 𝓝 R, 0 < g S :=
    (c.tendsto R).eventually (lt_mem_nhds h)
  have ne := (cont_base.tendsto R).eventually (eventually_ne_nhds u.independent)
  filter_upwards [ne,p (cont_base.mul (cont_m 0 3 4 5).neg) u.e,
    p (cont_base.mul (cont_m 0 1 3 5)) u.f,p (cont_base.mul (cont_m 0 1 4 5).neg) u.h,
    p (cont_base.mul (cont_m 0 1 3 4)) u.L,p (cont_base.mul (cont_m 2 3 4 5).neg) u.s,
    p (cont_base.mul (cont_m 1 2 3 5).neg) u.t,p (cont_base.mul (cont_m 1 2 4 5)) u.q,
    p (cont_base.mul (cont_m 1 2 3 4)) u.r,p (cont_base.mul (cont_m 0 2 3 5).neg) u.st,
    p (cont_base.mul (cont_m 0 1 2 5).neg) u.tq] with S a b c d e f g h i j k
  exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

theorem span_frame {R : Rows} (ne : base R ≠ 0) :
    Submodule.span ℝ (range ![R 1,R 3,R 4,R 5]) = ⊤ :=
  (Matrix.linearIndependent_rows_of_det_ne_zero (A := frame R 1 3 4 5) ne
    ).span_eq_top_of_card_eq_finrank (by simp)

theorem coords {R : Rows} (ne : base R ≠ 0) (X : Row) :
    ∃ a b c d : ℝ, X = a • R 1 + b • R 3 + c • R 4 + d • R 5 := by
  obtain ⟨u,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show X ∈ Submodule.span ℝ (range ![R 1,R 3,R 4,R 5]) by rw [span_frame ne]; trivial)
  rw [Fin.sum_univ_four] at eq
  exact ⟨u 0,u 1,u 2,u 3,eq.symm⟩

/-- A single four-row expansion for use with explicit models. -/
def triple (a b c d e f g h i : ℝ) :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

def volume (A B C D : Row) :=
  A 0 * triple (B 1) (B 2) (B 3) (C 1) (C 2) (C 3) (D 1) (D 2) (D 3)
  - A 1 * triple (B 0) (B 2) (B 3) (C 0) (C 2) (C 3) (D 0) (D 2) (D 3)
  + A 2 * triple (B 0) (B 1) (B 3) (C 0) (C 1) (C 3) (D 0) (D 1) (D 3)
  - A 3 * triple (B 0) (B 1) (B 2) (C 0) (C 1) (C 2) (D 0) (D 1) (D 2)

theorem four (R : Rows) (i j k l : Fin 6) :
    m R i j k l = volume (R i) (R j) (R k) (R l) := by
  unfold m
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change 1 * (R i 0) * triple (R j 1) (R j 2) (R j 3) (R k 1) (R k 2) (R k 3)
      (R l 1) (R l 2) (R l 3)
    + (-1)^1 * (R i 1) * triple (R j 0) (R j 2) (R j 3) (R k 0) (R k 2) (R k 3)
      (R l 0) (R l 2) (R l 3)
    + (-1)^2 * (R i 2) * triple (R j 0) (R j 1) (R j 3) (R k 0) (R k 1) (R k 3)
      (R l 0) (R l 1) (R l 3)
    + (-1)^3 * (R i 3) * triple (R j 0) (R j 1) (R j 2) (R k 0) (R k 1) (R k 2)
      (R l 0) (R l 1) (R l 2) = _
  unfold volume
  ring

end
end Tame.Minor
end

/-! ## Intrexagon.Relations -/
section

/-!
# The two free vertices in the four fixed frame rows

Use the same frame as the ordered columns. The signs of its minors
recover the two coefficient rows directly, in the order U, Z, W, A.
-/
namespace Tame.Minor
open Matrix Module Set
noncomputable section

def rows (u z w a e f h l : ℝ) : Rows :=
  ![![1,0,0,0],![0,1,0,0],![-a,-u,w,z],![0,0,1,0],![0,0,0,1],![-l,-e,h,f]]

def Expresses (R : Rows) (u z w a e f h l : ℝ) : Prop :=
  R 2 = (-u) • R 1 + z • R 4 + w • R 3 - a • R 0 ∧
  R 5 = (-e) • R 1 + f • R 4 + h • R 3 - l • R 0

private theorem frame_row (R : Rows) (a b c d : ℝ) :
    (![a,b,c,d] ᵥ* frame R 0 1 3 4) = a • R 0 + b • R 1 + c • R 3 + d • R 4 := by
  rw [vecMul_eq_sum,Fin.sum_univ_four]
  rfl

private theorem signed_row (R : Rows) (u z w a : ℝ) :
    (![-a,-u,w,z] ᵥ* frame R 0 1 3 4) = (-u) • R 1 + z • R 4 + w • R 3 - a • R 0 := by
  rw [frame_row,neg_smul,sub_eq_neg_add,add_assoc,add_assoc,add_comm (w • R 3),add_assoc]

theorem exists_expresses {R : Rows} (ne : m R 0 1 3 4 ≠ 0) :
    ∃ u z w a e f h l, Expresses R u z w a e f h l := by
  let S : Rows := ![R 0,R 0,R 0,R 1,R 3,R 4]
  have write (X : Row) :
      ∃ u z w a : ℝ, X = (-u) • R 1 + z • R 4 + w • R 3 - a • R 0 := by
    obtain ⟨a,b,c,d,p⟩ := coords (R := S) ne X
    refine ⟨-b,d,c,-a,?_⟩
    rw [← signed_row,neg_neg,neg_neg,frame_row]
    exact p
  obtain ⟨u,z,w,a,p⟩ := write (R 2)
  obtain ⟨e,f,h,l,g⟩ := write (R 5)
  exact ⟨u,z,w,a,e,f,h,l,p,g⟩

variable {R : Rows} {u z w a e f h l : ℝ}

/-- Factor all four rows through the fixed frame before taking the determinant. -/
theorem Expresses.ratio (rel : Expresses R u z w a e f h l) (i j k d : Fin 6) :
    m R i j k d = m (rows u z w a e f h l) i j k d * m R 0 1 3 4 := by
  let S := rows u z w a e f h l
  let B := frame R 0 1 3 4
  have row : ∀ r, R r = S r ᵥ* B := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    refine ⟨?_, ?_, rel.1.trans (signed_row ..).symm, ?_, ?_, rel.2.trans (signed_row ..).symm⟩
    all_goals simp [S,B,rows,frame_row]
  have eq : frame R i j k d = frame S i j k d * B := by
    apply Matrix.ext
    intro r
    apply congrFun
    revert r
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨row i,row j,row k,row d⟩
  unfold m
  rw [eq,Matrix.det_mul]

theorem Expresses.values (rel : Expresses R u z w a e f h l) :
    let B := m R 0 1 3 4
    base R = l*B ∧ -m R 0 3 4 5 = e*B ∧ m R 0 1 3 5 = f*B ∧ -m R 0 1 4 5 = h*B ∧
    -m R 2 3 4 5 = (u*l-a*e)*B ∧ -m R 1 2 3 5 = (z*l-a*f)*B ∧
    m R 1 2 4 5 = (w*l-a*h)*B ∧ m R 1 2 3 4 = a*B ∧
    -m R 0 2 3 5 = (u*f-z*e)*B ∧ -m R 0 1 2 5 = (z*h-w*f)*B ∧
    m R 0 1 2 4 = w*B ∧ -m R 0 1 2 3 = z*B ∧ -m R 0 2 3 4 = u*B := by
  have first (B C D : Row) :
      volume (rows u z w a e f h l 0) B C D = triple (B 1) (B 2) (B 3)
        (C 1) (C 2) (C 3) (D 1) (D 2) (D 3) := by simp [volume,rows]
  have second (B C D : Row) :
      volume (rows u z w a e f h l 1) B C D = -triple (B 0) (B 2) (B 3)
        (C 0) (C 2) (C 3) (D 0) (D 2) (D 3) := by simp [volume,rows]
  let S := rows u z w a e f h l
  let B := m R 0 1 3 4
  -- Factor out the common determinant for either orientation.
  have direct {i j k d} {c : ℝ} (eq : volume (S i) (S j) (S k) (S d) = c) :
      m R i j k d = c * B := by
    rw [rel.ratio,four (rows u z w a e f h l),← eq]
  have flipped {i j k d} {c : ℝ} (eq : -volume (S i) (S j) (S k) (S d) = c) :
      -m R i j k d = c * B := by
    rw [neg_eq_iff_eq_neg,← neg_mul]
    exact direct (neg_eq_iff_eq_neg.mp eq)
  dsimp only [base]
  repeat' apply And.intro
  all_goals first | apply direct | apply flipped
  all_goals unfold S
  all_goals try simp only [first,second]
  all_goals simp [rows,volume,triple]
  all_goals first | exact (sub_eq_neg_add ..).symm | exact (sub_eq_add_neg ..).symm

def Weights (u z w a e f h l : ℝ) : Prop :=
  0 < u ∧ 0 < z ∧ 0 < w ∧ 0 < a ∧ 0 < e ∧ 0 < f ∧ 0 < h ∧ 0 < l ∧
    0 < u*f-z*e ∧ 0 < z*h-w*f ∧ 0 < w*l-a*h

/-- The two missing signs propagate along the ordered columns. -/
theorem complete_signs (n : base R ≠ 0)
    (pe : 0 < base R * (-m R 0 3 4 5)) (pL : 0 < base R * m R 0 1 3 4)
    (ps : 0 < base R * (-m R 2 3 4 5)) (pt : 0 < base R * (-m R 1 2 3 5))
    (pq : 0 < base R * m R 1 2 4 5) (pr : 0 < base R * m R 1 2 3 4)
    (st : 0 < base R * (-m R 0 2 3 5)) (tq : 0 < base R * (-m R 0 1 2 5)) :
    Test R ∧ ∃ u z w a e f h l, Expresses R u z w a e f h l ∧ Weights u z w a e f h l := by
  obtain ⟨u,z,w,a,e,f,h,l,rel⟩ := exists_expresses (right_ne_zero_of_mul pL.ne')
  obtain ⟨hl,he,hf,hh,hs,ht,hq,ha,hsf,hth,_⟩ := rel.values
  have pos {x y : ℝ} (eq : y = x * m R 0 1 3 4) : 0 < base R * y ↔ 0 < x := by
    rw [eq,mul_left_comm,mul_pos_iff_of_pos_right pL]
  have pl := (pos hl).mp (mul_self_pos.mpr n)
  have p := (pos he).mp pe
  have s := (pos hs).mp ps
  have t := (pos ht).mp pt
  have q := (pos hq).mp pq
  have pa := (pos ha).mp pr
  have sf := (pos hsf).mp st
  have th := (pos hth).mp tq
  have next {x y b c : ℝ} (pb : 0 < b) (px : 0 < x*l-a*b)
      (py : 0 < y*l-a*c) (lt : 0 < x*c-y*b) : 0 < c := by
    apply pos_of_mul_pos_right _ px.le
    rw [show (x*l-a*b)*c = l*(x*c-y*b)+(y*l-a*c)*b by ring]
    exact add_pos (mul_pos pl lt) (mul_pos py pb)
  have pf := next p s t sf
  have ph := next pf t q th
  have first {x b : ℝ} (pb : 0 < b) (px : 0 < x*l-a*b) : 0 < x :=
    pos_of_mul_pos_left ((mul_pos pa pb).trans (sub_pos.mp px)) pl.le
  exact ⟨⟨n,pe,(pos hf).mpr pf,(pos hh).mpr ph,pL,ps,pt,pq,pr,st,tq⟩,
    u,z,w,a,e,f,h,l,rel,first p s,first pf t,first ph q,pa,p,pf,ph,pl,sf,th,q⟩

theorem Test.relations (v : Test R) :
    ∃ u z w a e f h l, Expresses R u z w a e f h l ∧ Weights u z w a e f h l :=
  (complete_signs v.independent v.e v.L v.s v.t v.q v.r v.st v.tq).2

end
end Tame.Minor
end

/-! ## Tame.Cyclic -/
section
/-! Adapted from Fixed_Return: Trefoil/Relabel and CyclicSourceOrder.
Only periodicity is needed to normalize the starting time. -/
namespace Tame
open Set
theorem polygon_range_rotate (w : Fin 6 → Space) (k : Fin 6) :
    range (polygonMap (fun i => w (i+k))) = range (polygonMap w) := by
  have sub (v : Fin 6 → Space) (j : Fin 6) :
      range (polygonMap (fun i => v (i+j))) ⊆ range (polygonMap v) := by
    rintro _ ⟨⟨i,s⟩,rfl⟩
    exact ⟨(i+j,s),by simp [polygonMap,add_right_comm]⟩
  exact Subset.antisymm (sub w k) (by simpa using sub (fun i => w (i+k)) (-k))

/-- Normalize a lifted turn while preserving the cyclic sequence of vertices. -/
theorem normalize_turn (K : Knot) (t : Fin 6 → ℝ)
    (asc : StrictMono t) (span : t 5 < t 0+1) :
    ∃ (u : Fin 6 → ℝ) (k : Fin 6), StrictMono u ∧ (∀ i, u i ∈ Ico 0 1) ∧
      K.curve ∘ u = fun i => (K.curve ∘ t) (i+k) := by
  classical
  let n : ℤ := ⌊t 0⌋
  have low (i : Fin 6) : (n:ℝ) ≤ t i :=
    (Int.floor_le (t 0)).trans (asc.monotone (Fin.zero_le i))
  have hi₀ : t 0<(n:ℝ)+1 := Int.lt_floor_add_one _
  have width (i j : Fin 6) : t i<t j+1 :=
    (asc.monotone (show i≤5 by omega)).trans_lt (span.trans_le
      (add_le_add_left (asc.monotone (Fin.zero_le j)) 1))
  have hi (i : Fin 6) : t i<(n:ℝ)+2 := by linarith [width i 0]
  have per (s : ℝ) (j : ℤ) : K.curve (s-j)=K.curve s := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x:=s) j
  let high := Finset.univ.filter (fun i => (n:ℝ)+1 ≤ t i)
  by_cases present : high.Nonempty
  · let k := high.min' present
    have hk : (n:ℝ)+1≤t k := (Finset.mem_filter.mp (high.min'_mem present)).2
    have below {j : Fin 6} (e : j<k) : t j<(n:ℝ)+1 := by
      by_contra! bad
      exact (not_le_of_gt e) (high.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩))
    let u (i : Fin 6) := if i.val+k.val < 6 then t (i+k)-(n:ℝ)-1 else t (i+k)-(n:ℝ)
    have index (i : Fin 6) : (i+k).val=(i.val+k.val)%6 := Fin.val_add _ _
    have sorted : StrictMono u := by
      intro i j lt
      have ij : i.val<j.val := lt
      by_cases wi : i.val+k.val<6 <;> by_cases wj : j.val+k.val<6
      · simp only [u,wi,wj,ite_true]; linarith [asc (show i+k<j+k from
          (show (i+k).val<(j+k).val by rw [index,index]; omega))]
      · simp only [u,wi,wj,ite_true,ite_false]; linarith [width (i+k) (j+k)]
      · omega
      · simp only [u,wi,wj,ite_false]; linarith [asc (show i+k<j+k from
          (show (i+k).val<(j+k).val by rw [index,index]; omega))]
    have bounds (i) : u i∈Ico (0:ℝ) 1 := by
      by_cases wrap : i.val+k.val<6
      · simp only [u,wrap,ite_true]
        have after := hk.trans (asc.monotone (show k ≤ (i+k) from
          (show k.val ≤ (i+k).val by rw [index]; omega)))
        constructor <;> linarith [hi (i+k)]
      · simp only [u,wrap,ite_false]
        have before := below (show i+k<k from (show (i+k).val<k.val by rw [index]; omega))
        constructor <;> linarith [low (i+k)]
    have vertices : K.curve ∘ u=fun i => (K.curve ∘ t) (i+k) := by
      funext i
      change K.curve (u i)=K.curve (t (i+k))
      by_cases w : i.val+k.val<6
      · simp only [u,w,ite_true]
        rw [show t (i+k)-(n:ℝ)-1=t (i+k)-((n+1:ℤ):ℝ) by push_cast; ring]
        exact per _ _
      · simp only [u,w,ite_false]; exact per _ _
    exact ⟨u,k,sorted,bounds,vertices⟩
  · let u (i : Fin 6) := t i-(n:ℝ)
    have vertices : K.curve ∘ u=K.curve ∘ t := funext (fun i => per _ n)
    refine ⟨u,0,fun i j e => sub_lt_sub_right (asc e) _,fun i => ?_,by rw [vertices]; simp only [add_zero]⟩
    have below : t i<(n:ℝ)+1 := by
      apply lt_of_not_ge
      intro ge
      exact present ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ge⟩⟩
    exact ⟨sub_nonneg.mpr (low i),by dsimp [u]; linarith⟩

end Tame
end

/-! ## Intrexagon.Strict -/
section

/-! # The strict witness predicate before the knot-type identification
The geometric construction preserves this predicate. Its soundness
is proved independently in Intrexagon.Certificate. -/
namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {v : Fin 6 → Space} {K : Knot}

def affineRow (p : Space) : Row := ![1,p 0,p 1,p 2]
def ordinary (v : Fin 6 → Space) : Rows := affineRow ∘ v

def shift (v : Fin 6 → Space) (k : Fin 6) : Fin 6 → Space := fun i => v (i+k)
def Certified (v : Fin 6 → Space) : Prop :=
  Test (ordinary v) ∨ Test (ordinary (shift v 1))

def HasCertificate (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ Certified (K.curve ∘ t)

theorem cont_affine : Continuous affineRow := by
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨continuous_const (y := (1 : ℝ)), (EuclideanSpace.proj 0).continuous,
    (EuclideanSpace.proj 1).continuous, (EuclideanSpace.proj 2).continuous⟩

theorem cont_ordinary : Continuous ordinary := by
  apply continuous_pi
  intro i
  exact cont_affine.comp (continuous_apply i)

theorem cont_shift (k : Fin 6) : Continuous (fun v => ordinary (shift v k)) :=
  cont_ordinary.comp (continuous_pi fun i => continuous_apply (i+k))

theorem Certified.stable (h : Certified v) : ∀ᶠ w in 𝓝 v, Certified w := by
  rcases h with h | h
  · exact ((cont_ordinary.tendsto v).eventually h.stable).mono (fun _ hw => Or.inl hw)
  · exact (((cont_shift 1).tendsto v).eventually h.stable).mono (fun _ hw => Or.inr hw)

end
end Tame.Minor
end

/-! ## Intrexagon.Signs -/
section

/-!
# Expanding nine minors in a common orientation

The determinant identities give their signed values simultaneously.
Positive factors can be discarded separately in each inequality.
-/
namespace Tame.Minor
noncomputable section

/-- The nine signed minors needed to establish all eleven certificate signs. -/
def minors (R : Rows) :=
  (base R,-m R 0 3 4 5,m R 0 1 3 4,-m R 2 3 4 5,
    -m R 1 2 3 5,m R 1 2 4 5,m R 1 2 3 4,-m R 0 2 3 5,-m R 0 1 2 5)

/-- A simultaneous expansion may be read in either orientation. -/
theorem test_expansion {R : Rows} {a e L s t q r u v : ℝ} (ε : ℝ)
    (eq : minors R = (a,e,L,s,t,q,r,u,v))
    (ha : 0 < ε*a) (he : 0 < ε*e)
    (hl : 0 < ε*L) (hs : 0 < ε*s) (ht : 0 < ε*t) (hq : 0 < ε*q)
    (hr : 0 < ε*r) (hu : 0 < ε*u) (hv : 0 < ε*v) : Test R := by
  simp only [minors,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  have ok {b : ℝ} (h : 0 < ε*b) : 0 < base R * b := by
    have pos := mul_pos ha h
    rw [mul_mul_mul_comm] at pos
    exact pos_of_mul_pos_right pos (mul_self_nonneg _)
  exact (complete_signs (right_ne_zero_of_mul ha.ne') (ok he) (ok hl) (ok hs) (ok ht)
    (ok hq) (ok hr) (ok hu) (ok hv)).1

end
end Tame.Minor
end

/-! ## Tame.Displacement -/
section

/-!
# Normal displacements at a record

Sections 6 and 8 of *Inscribed trefoils on tame knots*.  Coordinates are the
two row values (red, blue). Each signed height multiplies a column of the
normalized matrix; columns include their original signs.

The argument works for arbitrary filters. It does not require bounds on
the heights divided by the displacement amplitude. Cramer's rule recovers
both coefficients continuously from the residual and the varying columns.
-/

open Filter Topology

noncomputable section

namespace Tame.Displacement

abbrev Vertex := Fin 6
abbrev Plane := ℝ × ℝ
abbrev Columns := Vertex → Plane
abbrev Heights := Vertex → ℝ

/-- A positive (negative) coefficient is allowed only from an admitted side.
If both signs occur, the two nonnegative contributions may be combined
into one signed coefficient. -/
def Allowed (up down : Prop) (a : ℝ) : Prop :=
  (0 < a → up) ∧ (a < 0 → down)

/-- The original pair of scalar equations, with the coefficient first. -/
def mix (r : Columns) (c : Heights) : Plane :=
  (∑ k, c k * (r k).1, ∑ k, c k * (r k).2)

def InCone (r : Columns) (up down : Vertex → Prop) (v : Plane) : Prop :=
  ∃ c : Heights, (∀ k, Allowed (up k) (down k) (c k)) ∧ mix r c = v

def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A pair covers all active indices. A dummy index may pad the pair
in the cases of one or zero active indices. -/
def Covers (up down : Vertex → Prop) (i j : Vertex) : Prop :=
  ∀ k, up k ∨ down k → k = i ∨ k = j

def TwoActive (up down : Vertex → Prop) : Prop :=
  ∃ i j : Vertex, i ≠ j ∧ Covers up down i j

def Independent (r : Columns) : Prop := ∀ i j, i ≠ j → det (r i) (r j) ≠ 0

def pairMix (u w : Plane) (a b : ℝ) : Plane :=
  (a * u.1 + b * w.1, a * u.2 + b * w.2)

theorem allowed_zero (p q : Prop) : Allowed p q 0 := by
  simp [Allowed]

theorem Allowed.div_pos {p q : Prop} {a δ : ℝ} (ha : Allowed p q a)
    (hδ : 0 < δ) : Allowed p q (a / δ) := by
  refine ⟨fun hp => ha.1 ((div_pos_iff_of_pos_right hδ).mp hp), fun hn => ha.2 ?_⟩
  simpa only [zero_mul] using (div_lt_iff₀ hδ).mp hn

theorem sum_pair_reduction {i j : Vertex} (hij : i ≠ j)
    {c : Heights} (hzero : ∀ k, k ≠ i → k ≠ j → c k = 0)
    (f : Vertex → ℝ) :
    ∑ k, c k * f k = c i * f i + c j * f j := by
  rw [← Finset.sum_pair (f := fun k => c k * f k) hij]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [hzero k hk.1 hk.2, zero_mul]

theorem mix_eq_pair {up down : Vertex → Prop} {i j : Vertex} (hij : i ≠ j)
    (hs : Covers up down i j) (r : Columns) {c : Heights}
    (hc : ∀ k, Allowed (up k) (down k) (c k)) :
    mix r c = pairMix (r i) (r j) (c i) (c j) := by
  have hzero : ∀ k, k ≠ i → k ≠ j → c k = 0 := by
    intro k hi hj
    have hex : ¬(up k ∨ down k) := fun h => (hs k h).elim hi hj
    rcases lt_trichotomy (c k) 0 with h | h | h
    · exact False.elim (hex (.inr ((hc k).2 h)))
    · exact h
    · exact False.elim (hex (.inl ((hc k).1 h)))
  exact Prod.ext (sum_pair_reduction hij hzero (fun k => (r k).1))
    (sum_pair_reduction hij hzero (fun k => (r k).2))

theorem cramer_solve {u w : Plane} (v : Plane) (h : det u w ≠ 0) :
    pairMix u w (det v w / det u w) (det u v / det u w) = v := by
  apply Prod.ext <;> simp only [pairMix, div_mul_eq_mul_div, ← add_div]
    <;> apply (div_eq_iff h).2 <;> unfold det <;> ring

theorem cramer_unique {u w v : Plane} {a b : ℝ} (h : det u w ≠ 0)
    (he : pairMix u w a b = v) :
    det v w / det u w = a ∧ det u v / det u w = b := by
  subst v
  constructor <;> apply (div_eq_iff h).2 <;> simp only [det, pairMix] <;> ring

/-- A test for cone membership using precisely two signed scalar coordinates. -/
theorem inCone_iff_cramer {r : Columns} {up down : Vertex → Prop}
    {i j : Vertex} (hij : i ≠ j) (hs : Covers up down i j)
    (h : det (r i) (r j) ≠ 0) (v : Plane) :
    InCone r up down v ↔
      Allowed (up i) (down i) (det v (r j) / det (r i) (r j)) ∧
      Allowed (up j) (down j) (det (r i) v / det (r i) (r j)) := by
  constructor
  · rintro ⟨c, hc, he⟩
    rw [mix_eq_pair hij hs r hc] at he
    obtain ⟨h₁, h₂⟩ := cramer_unique h he
    rw [h₁, h₂]
    exact ⟨hc i, hc j⟩
  · rintro ⟨ha, hb⟩
    let a := det v (r j) / det (r i) (r j)
    let b := det (r i) v / det (r i) (r j)
    let c : Heights := fun k => if k = i then a else if k = j then b else 0
    have hc : ∀ k, Allowed (up k) (down k) (c k) := by
      intro k
      by_cases hi : k = i
      · subst k
        simpa only [c, if_true] using ha
      by_cases hj : k = j
      · subst k
        simpa only [c, if_neg hi, if_true] using hb
      simp only [c, if_neg hi, if_neg hj]
      exact allowed_zero _ _
    refine ⟨c, hc, ?_⟩
    rw [mix_eq_pair hij hs r hc]
    simpa only [c, if_true, if_neg (Ne.symm hij), a, b] using cramer_solve v h

section Limits

variable {α : Type*} {l : Filter α}

theorem det_tendsto {u w : α → Plane} {u₀ w₀ : Plane}
    (hu : Tendsto u l (𝓝 u₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun z => det (u z) (w z)) l (𝓝 (det u₀ w₀)) :=
  (hu.fst_nhds.mul hw.snd_nhds).sub (hu.snd_nhds.mul hw.fst_nhds)

theorem eventually_not_allowed {p q : Prop} {a : α → ℝ} {a₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (h : ¬Allowed p q a₀) :
    ∀ᶠ z in l, ¬Allowed p q (a z) := by
  rcases not_and_or.mp h with h | h
  · obtain ⟨ht, hp⟩ := Classical.not_imp.mp h
    exact (ha.eventually_const_lt ht).mono fun _ hz he => hp (he.1 hz)
  · obtain ⟨ht, hq⟩ := Classical.not_imp.mp h
    exact (ha.eventually_lt_const ht).mono fun _ hz he => hq (he.2 hz)

/-- Under the two-active bound, a displacement outside the limit cone
also avoids all sufficiently close systems with the same sign restrictions. -/
theorem eventually_not_inCone {r : α → Columns} {r₀ : Columns}
    {v : α → Plane} {v₀ : Plane} {up down : Vertex → Prop}
    (hr : ∀ k, Tendsto (fun z => r z k) l (𝓝 (r₀ k)))
    (hv : Tendsto v l (𝓝 v₀)) (ha : TwoActive up down)
    (hind : Independent r₀) (hout : ¬InCone r₀ up down v₀) :
    ∀ᶠ z in l, ¬InCone (r z) up down (v z) := by
  obtain ⟨i, j, hij, hs⟩ := ha
  have hdet := hind i j hij
  have hd := det_tendsto (hr i) (hr j)
  have hne := hd.eventually_ne hdet
  rw [inCone_iff_cramer hij hs hdet] at hout
  rcases not_and_or.mp hout with hl | hr'
  · have hl' := eventually_not_allowed ((det_tendsto hv (hr j)).div hd hdet) hl
    exact (hne.and hl').mono fun z hz hin =>
      hz.2 (((inCone_iff_cramer hij hs hz.1 (v z)).mp hin).1)
  · have hr'' := eventually_not_allowed ((det_tendsto (hr i) hv).div hd hdet) hr'
    exact (hne.and hr'').mono fun z hz hin =>
      hz.2 (((inCone_iff_cramer hij hs hz.1 (v z)).mp hin).2)

/-- The limit of the two scalar equations belongs to the admitted cone.
The amplitude may tend to zero arbitrarily fast. -/
theorem inCone_of_scaled_records [l.NeBot] {r : α → Columns} {r₀ : Columns}
    {v : α → Plane} {v₀ : Plane} {up down : Vertex → Prop}
    {h : α → Heights} {δ : α → ℝ}
    (hr : ∀ k, Tendsto (fun z => r z k) l (𝓝 (r₀ k)))
    (hv : Tendsto v l (𝓝 v₀)) (ha : TwoActive up down)
    (hind : Independent r₀)
    (hh : ∀ᶠ z in l, ∀ k, Allowed (up k) (down k) (h z k))
    (hδ : ∀ᶠ z in l, 0 < δ z)
    (he : ∀ᶠ z in l, mix (r z) (fun k => h z k / δ z) = v z) :
    InCone r₀ up down v₀ := by
  by_contra hout
  have hex := eventually_not_inCone hr hv ha hind hout
  obtain ⟨z, hz, hpos, hgt, heq⟩ := (hex.and (hh.and (hδ.and he))).exists
  exact hz ⟨_, fun k => (hpos k).div_pos hgt, heq⟩

end Limits

section Records

variable {X : Type*} [TopologicalSpace X]

/-- Membership in the positive or negative side of the fixed plane
is recorded by the closure of the corresponding strict sign set. -/
def upAt (height : X → ℝ) (x : X) : Prop := x ∈ closure {y | 0 < height y}
def downAt (height : X → ℝ) (x : X) : Prop := x ∈ closure {y | height y < 0}

theorem eventually_implies_of_closed {p : X → Prop} (hp : IsClosed {x | p x}) (x : X) :
    ∀ᶠ y in 𝓝 x, p y → p x := by
  by_cases hx : p x
  · exact Eventually.of_forall fun _ _ => hx
  · have h : ∀ᶠ y in 𝓝 x, ¬p y := hp.isOpen_compl.mem_nhds hx
    exact h.mono fun _ hy hy' => (hy hy').elim

theorem eventually_allowed_at (height : X → ℝ) (x : X) :
    ∀ᶠ y in 𝓝 x, Allowed (upAt height x) (downAt height x) (height y) := by
  have hu := eventually_implies_of_closed (p := upAt height) isClosed_closure x
  have hd := eventually_implies_of_closed (p := downAt height) isClosed_closure x
  exact (hu.and hd).mono fun _ hy =>
    ⟨fun hp => hy.1 (subset_closure hp), fun hn => hy.2 (subset_closure hn)⟩

end Records

end Tame.Displacement
end
end

/-! ## Tame.Model -/
section

/-! # The six model columns

Vertices have cyclic order A,U,V,W,Z,D. The indices used for the columns are
instead V,U,Z,W,A,D, the order of the unoriented slopes. The two rows
are divided by the *nominal* stations b,d, including after a perturbation.
-/

noncomputable section

namespace Tame.Model

def ξ (μ s : ℝ) := μ * s - μ * (s - 1) / 4

def X (μ s : ℝ) := ξ μ s / s

def frac (s : ℝ) := (s - 1) / s

/-- Columns after reversing V,U,A,D to put them in the first quadrant. -/
def dir (p μ κ b d : ℝ) : Fin 6 → ℝ × ℝ
  | 0 => (1 / b, 0)
  | 1 => ((1 - κ) * frac b, κ * frac d)
  | 2 => (p + X μ b, p - X μ d)
  | 3 => (1 - p - X μ b, 1 - p + X μ d)
  | 4 => (κ * frac b, (1 - κ) * frac d)
  | 5 => (0, 1 / d)

/-- The positive margin for the transverse term. -/
theorem bounds_X {μ s : ℝ} (hm : 0 < μ) (hs : 1 < s) :
    3 * μ / 4 < X μ s ∧ X μ s < μ := by
  have h : 0 < s := by linarith
  unfold X ξ
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · linarith
  · linarith [mul_pos hm (sub_pos.mpr hs)]

theorem bounds_frac {s : ℝ} (hs : 1 < s) : 0 < frac s ∧ frac s < 1 := by
  have h : 0 < s := by linarith
  exact ⟨div_pos (by linarith) h, (div_lt_iff₀ h).mpr (by linarith)⟩

/-- A sign and angular certificate with pairwise disjoint open sectors. -/
structure Sectors (f : Fin 6 → ℝ × ℝ) : Prop where
  Vx : 0 < (f 0).1
  Vy : (f 0).2 = 0
  Uy : 0 < (f 1).2
  U : 3 * (f 1).2 < (f 1).1
  Zlo : (f 2).1 < 3 * (f 2).2
  Zhi : (f 2).2 < (f 2).1
  Wlo : (f 3).1 < (f 3).2
  Whi : (f 3).2 < 3 * (f 3).1
  Ax : 0 < (f 4).1
  A : 3 * (f 4).1 < (f 4).2
  Dx : (f 5).1 = 0
  Dy : 0 < (f 5).2

theorem sectors {p μ κ b d : ℝ} (_hp : 0 < p) (_hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (hb : 1 < b) (hd : 1 < d)
    (hkb : 4 * κ < (b - 1) / b) (hkd : 4 * κ < (d - 1) / d) :
    Sectors (dir p μ κ b d) := by
  obtain ⟨xb, xb'⟩ := bounds_X hm hb
  obtain ⟨xd, xd'⟩ := bounds_X hm hd
  obtain ⟨fb, fb'⟩ := bounds_frac hb
  obtain ⟨fd, fd'⟩ := bounds_frac hd
  change 4 * κ < frac b at hkb
  change 4 * κ < frac d at hkd
  have ub := mul_lt_of_lt_one_right hk fb'
  have ud := mul_lt_of_lt_one_right hk fd'
  constructor <;> simp only [dir]
  · exact one_div_pos.mpr (by linarith)
  · exact mul_pos hk fd
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact mul_pos hk fb
  · linarith
  · exact one_div_pos.mpr (by linarith)

/-- Angular coordinate on the full closed first quadrant, including the vertical ray. -/
def angle (v : ℝ × ℝ) := v.2 / (v.1 + v.2)

theorem angle_lt {v w : ℝ × ℝ} (p : 0 < v.1 + v.2) (q : 0 < w.1 + w.2) :
    angle v < angle w ↔ v.2 * w.1 < v.1 * w.2 := by
  rw [angle,angle,div_lt_div_iff₀ p q,mul_add,mul_add,mul_comm w.2,mul_comm w.2,
    add_lt_add_iff_right]

def Ordered (f : Fin 6 → ℝ × ℝ) : Prop :=
  ∀ i j : Fin 6, i < j → 0 < (f i).1 * (f j).2 - (f j).1 * (f i).2

/-- In the positive half-plane, checking consecutive columns suffices. -/
theorem ordered_of_adjacent {f : Fin 6 → ℝ × ℝ}
    (p : ∀ i, 0 < (f i).1 + (f i).2)
    (step : ∀ i : Fin 5, (f i.castSucc).2 * (f i.succ).1 <
        (f i.castSucc).1 * (f i.succ).2) : Ordered f := by
  have inc : StrictMono (fun i => angle (f i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => (angle_lt (p _) (p _)).mpr (step i)
  intro i j lt
  rw [mul_comm (f j).1]
  exact sub_pos.mpr ((angle_lt (p i) (p j)).mp (inc lt))

/-- For columns between the positive axes only the three interior turns need checking. -/
theorem ordered_between_axes {f : Fin 6 → ℝ × ℝ}
    (vx : 0 < (f 0).1) (vy : (f 0).2 = 0)
    (ux : 0 < (f 1).1) (uy : 0 < (f 1).2)
    (zx : 0 < (f 2).1) (zy : 0 < (f 2).2)
    (wx : 0 < (f 3).1) (wy : 0 < (f 3).2)
    (ax : 0 < (f 4).1) (ay : 0 < (f 4).2)
    (dx : (f 5).1 = 0) (dy : 0 < (f 5).2)
    (uz : (f 1).2 * (f 2).1 < (f 1).1 * (f 2).2)
    (zw : (f 2).2 * (f 3).1 < (f 2).1 * (f 3).2)
    (wa : (f 3).2 * (f 4).1 < (f 3).1 * (f 4).2) : Ordered f := by
  have a : (f 0).2 * (f 1).1 < (f 0).1 * (f 1).2 := by
    rw [vy,zero_mul]; exact mul_pos vx uy
  have b : (f 4).2 * (f 5).1 < (f 4).1 * (f 5).2 := by
    rw [dx,mul_zero]; exact mul_pos ax dy
  apply ordered_of_adjacent <;> simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  · exact ⟨by rw [vy,add_zero]; exact vx, add_pos ux uy, add_pos zx zy, add_pos wx wy,
      add_pos ax ay, by change 0 < (f 5).1 + (f 5).2; rw [dx,zero_add]; exact dy⟩
  exact ⟨a,uz,zw,wa,b⟩

theorem Sectors.ordered {f : Fin 6 → ℝ × ℝ} (h : Sectors f) : Ordered f := by
  have gap {x y : ℝ} (a : x < y) (b : y < 3 * x) : 0 < x := by linarith
  have zy := gap h.Zhi h.Zlo
  have wx := gap h.Wlo h.Whi
  have zx := zy.trans h.Zhi
  have wy := wx.trans h.Wlo
  have ux := (mul_pos (by norm_num : (0 : ℝ) < 3) h.Uy).trans h.U
  have ay := (mul_pos (by norm_num : (0 : ℝ) < 3) h.Ax).trans h.A
  refine ordered_between_axes h.Vx h.Vy ux h.Uy zx zy wx wy h.Ax ay h.Dx h.Dy ?_ ?_ ?_
  · refine (mul_lt_mul_of_pos_left h.Zlo h.Uy).trans ?_
    rw [← mul_assoc,mul_comm _ 3]
    exact mul_lt_mul_of_pos_right h.U zy
  · exact (mul_lt_mul_of_pos_right h.Zhi wx).trans (mul_lt_mul_of_pos_left h.Wlo zx)
  · refine (mul_lt_mul_of_pos_right h.Whi h.Ax).trans ?_
    rw [mul_assoc,mul_left_comm]
    exact mul_lt_mul_of_pos_left h.A wx

theorem Sectors.det {f : Fin 6 → ℝ × ℝ} (h : Sectors f) (i j : Fin 6) (hij : i < j) :
    (f i).1 * (f j).2 > (f i).2 * (f j).1 := by
  rw [mul_comm (f i).2]
  exact sub_pos.mp (h.ordered _ _ hij)

theorem Sectors.second_pos {f : Fin 6 → ℝ × ℝ} (sec : Sectors f)
    {i : Fin 6} (hi : 0 < i) : 0 < (f i).2 := by
  have d := sec.det 0 i hi
  rw [sec.Vy,zero_mul] at d
  exact pos_of_mul_pos_right d sec.Vx.le

theorem Sectors.first_pos {f : Fin 6 → ℝ × ℝ} (sec : Sectors f)
    {i : Fin 6} (hi : i < 5) : 0 < (f i).1 := by
  have d := sec.det i 5 hi
  rw [sec.Dx,mul_zero] at d
  exact pos_of_mul_pos_left d sec.Dy.le

/-- Every direction is nonnegative and nonzero. -/
theorem Sectors.first {f : Fin 6 → ℝ × ℝ} (h : Sectors f) (i : Fin 6) :
    0 ≤ (f i).1 ∧ 0 ≤ (f i).2 ∧ 0 < (f i).1 + (f i).2 := by
  rcases (Fin.zero_le i).eq_or_lt with e|hi
  · rw [← e,h.Vy,add_zero]
    exact ⟨h.Vx.le,le_rfl,h.Vx⟩
  have y := h.second_pos hi
  have x : 0 ≤ (f i).1 := by
    rcases (Fin.le_last i).lt_or_eq with lt|e
    · exact (h.first_pos lt).le
    exact (congrArg (fun j => (f j).1) e).trans h.Dx |>.symm.le
  exact ⟨x,y.le,add_pos_of_nonneg_of_pos x y⟩

/-! ## The frame formula and the two row relations

Every spatial position is treated one scalar coordinate at a time.
In particular the frame calculation applies to a height above any plane.
-/

abbrev Point := ℝ × ℝ × ℝ

def V (μ κ b : ℝ) : Point := (b, ξ μ b, (1 - 2 * κ) * (b - 1))

def D (μ κ d : ℝ) : Point := (d, -ξ μ d, -(1 - 2 * κ) * (d - 1))

/-- Position of each model vertex, allowing arbitrary changed hit triples. -/
def vertex (p : ℝ) (v w : Point) : Fin 6 → Point
  | 0 => v
  | 1 => (0,0,-1)
  | 2 => (1,1-p,0)
  | 3 => (1,-p,0)
  | 4 => (0,0,1)
  | 5 => w

/-- The same affine interpolation serves for scalar heights and spatial points. -/
def frame (p : ℝ) (h : Fin 6 → ℝ) (q : Point) : ℝ :=
  1/2 * (h 4 + h 1) +
    (q.1 * ((1-p)*h 3 + p*h 2 - 1/2 * (h 4 + h 1)) +
      q.2.1 * (h 2 - h 3) + q.2.2 * (1/2 * (h 4 - h 1)))

/-- Normalized reoriented columns for arbitrary perturbed hit coordinates. -/
def changed (p b d : ℝ) (v w : Point) : Fin 6 → ℝ × ℝ
  | 0 => (1/b, 0)
  | 1 => ((v.1 - 1 + v.2.2)/(2*b), (w.1 - 1 + w.2.2)/(2*d))
  | 2 => ((p*v.1 + v.2.1)/b, (p*w.1 + w.2.1)/d)
  | 3 => (((1-p)*v.1 - v.2.1)/b, ((1-p)*w.1 - w.2.1)/d)
  | 4 => ((v.1 - 1 - v.2.2)/(2*b), (w.1 - 1 - w.2.2)/(2*d))
  | 5 => (0, 1/d)

theorem changed_nominal (p μ κ b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    changed p b d (V μ κ b) (D μ κ d) = dir p μ κ b d := by
  have lo (s : ℝ) : (s - 1 - (1 - 2*κ)*(s - 1))/(2*s) = κ * frac s := by
    rw [div_mul_eq_div_div,frac,← mul_div_assoc]
    congr 1
    ring
  have hi (s : ℝ) : (s - 1 + (1 - 2*κ)*(s - 1))/(2*s) = (1-κ) * frac s := by
    rw [div_mul_eq_div_div,frac,← mul_div_assoc]
    congr 1
    ring
  funext i
  fin_cases i <;> simp only [changed,V,D,dir,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,hi,lo] <;>
    simp [add_div,sub_div,mul_div_cancel_right₀ _ hb,mul_div_cancel_right₀ _ hd,X]

/-- The frame coefficients at V,U,A,D are negated to restore the signed rows. -/
def row (r : Fin 6 → ℝ) (h : Fin 6 → ℝ) : ℝ :=
  -r 1*h 1 + r 2*h 2 + r 3*h 3 - r 4*h 4 - (r 0*h 0 + r 5*h 5)

def kernel (f : Fin 6 → ℝ × ℝ) (h : Fin 6 → ℝ) : Prop :=
  row (fun i => (f i).1) h = 0 ∧ row (fun i => (f i).2) h = 0

/-! ## Uniform stability under changes to the two triples -/

open Filter Topology

theorem Sectors.stable {α : Type*} [TopologicalSpace α] {a : α}
    {F : α → Fin 6 → ℝ × ℝ} (ha : Sectors (F a))
    (hc : ∀ i, ContinuousAt (fun t => F t i) a)
    (hv : ∀ t, (F t 0).2 = 0) (hd : ∀ t, (F t 5).1 = 0) :
    ∀ᶠ t in 𝓝 a, Sectors (F t) := by
  have x (i : Fin 6) : ContinuousAt (fun t => (F t i).1) a := (hc i).fst
  have y (i : Fin 6) : ContinuousAt (fun t => (F t i).2) a := (hc i).snd
  have c (r : ℝ) : ContinuousAt (fun _ : α => r) a := continuousAt_const
  filter_upwards [(c 0).eventually_lt (x 0) ha.Vx, (c 0).eventually_lt (y 1) ha.Uy,
    ((c 3).mul (y 1)).eventually_lt (x 1) ha.U,
    (x 2).eventually_lt ((c 3).mul (y 2)) ha.Zlo, (y 2).eventually_lt (x 2) ha.Zhi,
    (x 3).eventually_lt (y 3) ha.Wlo, (y 3).eventually_lt ((c 3).mul (x 3)) ha.Whi,
    (c 0).eventually_lt (x 4) ha.Ax, ((c 3).mul (x 4)).eventually_lt (y 4) ha.A,
    (c 0).eventually_lt (y 5) ha.Dy] with t vx uy u zl zh wl wh ax a dy
  exact ⟨vx,hv t,uy,u,zl,zh,wl,wh,ax,a,hd t,dy⟩

/-- e is an independent additive change to the two triples, not a change in
the nominal station factors used to normalize the rows. -/
def moved (p μ κ : ℝ) (q : ℝ × ℝ) (e : Point × Point) :=
  changed p q.1 q.2 (V μ κ q.1 + e.1) (D μ κ q.2 + e.2)

theorem changed_tendsto (p : ℝ) {α : Type*} {l : Filter α}
    {B D : α → ℝ} {v y : α → Point} {B₀ D₀ : ℝ} {v₀ y₀ : Point}
    (hb : Tendsto B l (𝓝 B₀)) (hd : Tendsto D l (𝓝 D₀))
    (hv : Tendsto v l (𝓝 v₀)) (hy : Tendsto y l (𝓝 y₀))
    (b0 : B₀ ≠ 0) (d0 : D₀ ≠ 0) (i : Fin 6) :
    Tendsto (fun a => changed p (B a) (D a) (v a) (y a) i) l
      (𝓝 (changed p B₀ D₀ v₀ y₀ i)) := by
  have hc : ContinuousAt (fun z : ℝ × ℝ × Point × Point =>
      changed p z.1 z.2.1 z.2.2.1 z.2.2.2 i) (B₀,D₀,v₀,y₀) := by
    fin_cases i <;> simp [changed] <;> fun_prop (disch := simp [b0, d0])
  exact hc.tendsto.comp (hb.prodMk_nhds (hd.prodMk_nhds (hv.prodMk_nhds hy)))

theorem uniform_stability {p μ κ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (stations : ∀ q ∈ K, 1 < q.1 ∧ 1 < q.2 ∧ 4*κ < frac q.1 ∧ 4*κ < frac q.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ∀ e : Point × Point, dist e 0 < ε →
      Sectors (moved p μ κ q e) := by
  have all : ∀ᶠ e in 𝓝 (0 : Point × Point), ∀ q ∈ K, Sectors (moved p μ κ q e) := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    obtain ⟨hb,hd,hkb,hkd⟩ := stations q hq
    have b := (zero_lt_one.trans hb).ne'
    have d := (zero_lt_one.trans hd).ne'
    refine Sectors.stable (F := fun z : (Point × Point) × (ℝ × ℝ) => moved p μ κ z.2 z.1) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    · simp only [moved,Prod.fst_zero,Prod.snd_zero,add_zero,changed_nominal _ _ _ _ _ b d]
      exact sectors hp hp' hm hmp hm' hk hb hd hkb hkd
    intro i
    let a : (Point × Point) × (ℝ × ℝ) := (0,q)
    have f := continuous_snd.tendsto a
    have r : Continuous (fun z : (Point × Point) × (ℝ × ℝ) => V μ κ z.2.1 + z.1.1) := by
      unfold V ξ
      fun_prop
    have s : Continuous (fun z : (Point × Point) × (ℝ × ℝ) => D μ κ z.2.2 + z.1.2) := by
      unfold D ξ
      fun_prop
    exact changed_tendsto p f.fst_nhds f.snd_nhds (r.tendsto a) (s.tendsto a) b d i
  obtain ⟨ε,pos,h⟩ := Metric.eventually_nhds_iff.mp all
  exact ⟨ε,pos,fun q hq e he => h he q hq⟩

/-! ## Four-point independence -/

/-- Restore the signs of the physical columns. -/
def orient (i : Fin 6) : ℝ := if i = 2 ∨ i = 3 then 1 else -1

theorem orient_ne (i : Fin 6) : orient i ≠ 0 := by
  unfold orient
  split <;> norm_num

theorem row_sum (r h : Fin 6 → ℝ) :
    row r h = ∑ i, h i * (orient i * r i) := by
  rw [row, sub_add_eq_sub_sub, sub_eq_add_neg _ (r 0*h 0), add_comm _ (-(r 0*h 0))]
  simp [Fin.sum_univ_succ, orient, sub_eq_add_neg, mul_comm, add_assoc]

/-- A height satisfying both equations and supported on at most two labels vanishes. -/
theorem Sectors.kernel_pair {f : Fin 6 → ℝ × ℝ} (h : Sectors f)
    {c : Fin 6 → ℝ} (hk : kernel f c) {i j : Fin 6} (hij : i < j)
    (hs : ∀ k, k ≠ i → k ≠ j → c k = 0) : ∀ k, c k = 0 := by
  have nd := (sub_pos.mpr (h.det i j hij)).ne'
  obtain ⟨r,b⟩ := hk
  rw [row_sum,Displacement.sum_pair_reduction hij.ne hs,← mul_assoc,← mul_assoc] at r b
  have eq : Displacement.pairMix (f i) (f j) (c i * orient i) (c j * orient j) = 0 :=
    Prod.ext r b
  obtain ⟨ei,ej⟩ := Displacement.cramer_unique nd eq
  simp only [Displacement.det,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_mul,sub_zero,zero_div] at ei ej
  intro k
  by_cases hi : k = i
  · rw [hi]; exact (mul_eq_zero.mp ei.symm).resolve_right (orient_ne i)
  by_cases hj : k = j
  · rw [hj]; exact (mul_eq_zero.mp ej.symm).resolve_right (orient_ne j)
  exact hs k hi hj

end Tame.Model
end
end

/-! ## Tame.Lift -/
section

/-!
# Lifting a planar record

The first case of the signed-column lemma. The frame is allowed to be
singular. The height vector annihilates both relations on the six vertices.
If a triple with zero heights spans the image plane and another height is
nonzero, the new affine map is an equivalence.
-/

namespace Tame.Lift
open Model
noncomputable section

/-- Send indices in traversal order (A,U,V,W,Z,D) to their column indices
(V,U,Z,W,A,D). -/
def cyclicIndex : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 1
  | 2 => 0
  | 3 => 3
  | 4 => 2
  | 5 => 5

end
end Tame.Lift

namespace Tame.Ray.Box
open Lift

def modelToCyclic : Fin 6 → Fin 6 := ![2,1,4,3,0,5]

@[simp] theorem cyclicIndex_modelToCyclic (i : Fin 6) :
    cyclicIndex (modelToCyclic i) = i := by fin_cases i <;> rfl

theorem modelToCyclic_injective : Function.Injective modelToCyclic :=
  (show Function.LeftInverse cyclicIndex modelToCyclic from cyclicIndex_modelToCyclic).injective

end Tame.Ray.Box

namespace Tame.Lift
open Model
noncomputable section

theorem cyclicIndex_bijective : Function.Bijective cyclicIndex :=
  Finite.surjective_iff_bijective.mp fun i =>
    ⟨_,Ray.Box.cyclicIndex_modelToCyclic i⟩

def toSpace (q : Point) : Space := !₂[q.1,q.2.1,q.2.2]

/-- Model vertices in column order. Compose with cyclicIndex for polygon edges. -/
def modelSpaceVertex (p : ℝ) (v w : Point) (r : Fin 6) : Space :=
  toSpace (vertex p v w r)

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] (A U W Z : E) (p : ℝ)

/-- The affine map from the model frame to the four assigned endpoints. -/
def frameMap : Space →ᵃ[ℝ] E :=
  let O := (1/2 : ℝ) • (A + U)
  let B := (1-p) • W + p • Z
  AffineMap.const ℝ Space O +
    ((EuclideanSpace.projₗ 0).smulRight (B-O) +
     (EuclideanSpace.projₗ 1).smulRight (Z-W) +
     (EuclideanSpace.projₗ 2).smulRight ((1/2 : ℝ) • (A-U)) :
        Space →ₗ[ℝ] E).toAffineMap

theorem frameMap_apply (q : Point) :
    frameMap A U W Z p (toSpace q) =
      (1/2 : ℝ) • (A + U) +
      (q.1 • ((1-p) • W + p • Z - (1/2 : ℝ) • (A + U)) +
       q.2.1 • (Z-W) + q.2.2 • ((1/2 : ℝ) • (A-U))) := by
  rfl

/-- Signed barycentric coordinates relative to an arbitrary origin.
The same formula controls the four assigned vertices, the image span
and scalar projections. -/
theorem frameMap_relative (x : Space) (P : E) :
    frameMap A U W Z p x - P =
      (-((x 0-1+x 2)/2)) • (U-P) + (p*x 0+x 1) • (Z-P) +
      ((1-p)*x 0-x 1) • (W-P) - ((x 0-1-x 2)/2) • (A-P) := by
  change (1/2 : ℝ) • (A + U) +
    (x 0 • ((1-p) • W + p • Z - (1/2 : ℝ) • (A + U)) +
     x 1 • (Z-W) + x 2 • ((1/2 : ℝ) • (A-U))) - P = _
  module

theorem frameMap_mem (M : Submodule ℝ E) (x : Space) (P : E)
    (a : A-P ∈ M) (u : U-P ∈ M) (w : W-P ∈ M) (z : Z-P ∈ M) :
    frameMap A U W Z p x - P ∈ M := by
  rw [frameMap_relative]
  exact M.sub_mem (M.add_mem (M.add_mem (M.smul_mem _ u) (M.smul_mem _ z))
    (M.smul_mem _ w)) (M.smul_mem _ a)

/-- The split endpoints and the two changed hits, in column order. -/
def framePoints (v w : Point) : Fin 6 → E :=
  ![frameMap A U W Z p (toSpace v), U, Z, W, A, frameMap A U W Z p (toSpace w)]

theorem frameMap_projection (v w : Point) (r : Fin 6) :
    frameMap A U W Z p (modelSpaceVertex p v w r) = framePoints A U W Z p v w r := by
  revert r
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨rfl, show frameMap A U W Z p (toSpace (0,0,-1)) = U from ?_,
    show frameMap A U W Z p (toSpace (1,1-p,0)) = Z from ?_,
    show frameMap A U W Z p (toSpace (1,-p,0)) = W from ?_,
    show frameMap A U W Z p (toSpace (0,0,1)) = A from ?_, rfl⟩
  all_goals apply sub_eq_zero.mp; rw [frameMap_relative]; simp [toSpace]

end

end
end Tame.Lift

namespace Tame.Model
open Lift

theorem row_equations (p b d : ℝ)
    (v w : Point) (h : Fin 6 → ℝ) :
    row (fun i => (changed p b d v w i).1) h = (frame p h v - h 0)/b ∧
    row (fun i => (changed p b d v w i).2) h = (frame p h w - h 5)/d := by
  have eval (q : Point) :
      frame p h q = -((q.1-1+q.2.2)/2)*h 1 + (p*q.1+q.2.1)*h 2 +
        ((1-p)*q.1-q.2.1)*h 3 - ((q.1-1-q.2.2)/2)*h 4 := by
    have e := frameMap_relative (h 4) (h 1) (h 3) (h 2) p (toSpace q) 0
    simp only [sub_zero] at e
    exact e
  simp only [row,changed,zero_mul,zero_add,add_zero,eval,div_mul_eq_div_div,← neg_div,
    div_mul_eq_mul_div,one_mul,← add_div,← sub_div,and_true]

theorem kernel_iff_frame (p b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)
    (v w : Point) (h : Fin 6 → ℝ) :
    kernel (changed p b d v w) h ↔ frame p h v = h 0 ∧ frame p h w = h 5 := by
  obtain ⟨r,u⟩ := row_equations p b d v w h
  simp only [kernel, r, u, div_eq_zero_iff, hb, hd, or_false, sub_eq_zero]

end Tame.Model

namespace Tame.Lift
open Model
noncomputable section

/-- Realize every height in the two-row kernel by an actual affine functional. -/
theorem scalar_of_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    {h : Fin 6 → ℝ} (ker : kernel (changed p b d v w) h) :
    ∃ a : Space →ᵃ[ℝ] ℝ, ∀ r, a (modelSpaceVertex p v w r) = h r := by
  obtain ⟨a,z⟩ := (kernel_iff_frame p b d hb hd v w h).mp ker
  refine ⟨frameMap (h 4) (h 1) (h 3) (h 2) p, ?_⟩
  simp only [frameMap_projection, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨a, rfl, rfl, rfl, rfl, z⟩

/-- The codomain of the original projection and of its lift is the same
ambient space. The two fixed differences span the plane and n is transverse. -/
def Transverse (P : Fin 6 → Space) (n : Space) (i j k : Fin 6) : Prop :=
  Submodule.span ℝ {P j - P i, P k - P i, n} = ⊤

def InPlane (P : Fin 6 → Space) (i j k l : Fin 6) : Prop :=
  P l - P i ∈ Submodule.span ℝ {P j - P i, P k - P i}

theorem invertible_lift {Q P : Fin 6 → Space} {n : Space} {h : Fin 6 → ℝ}
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse P n i j k) (plane : InPlane P i j k l)
    (g : Space →ᵃ[ℝ] Space) (eq : ∀ r, g (Q r) = P r + h r • n) :
    Function.Bijective g := by
  let R := LinearMap.range g.linear
  have mem (r : Fin 6) : P r + h r • n - P i ∈ R := by
    refine ⟨Q r - Q i, ?_⟩
    have he := g.linear_apply_vsub (Q r) (Q i)
    rwa [vsub_eq_sub, vsub_eq_sub, eq r, eq i, hi, zero_smul, add_zero] at he
  have mj : P j - P i ∈ R := by simpa only [hj,zero_smul,add_zero] using mem j
  have mk : P k - P i ∈ R := by simpa only [hk,zero_smul,add_zero] using mem k
  have ml : P l - P i ∈ R := by
    obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp plane
    exact e ▸ R.add_mem (R.smul_mem a mj) (R.smul_mem b mk)
  have mn : n ∈ R := by
    apply (R.smul_mem_iff hl).mp
    have e : P l + h l • n - P i - (P l - P i) = h l • n := by abel
    exact e ▸ R.sub_mem (mem l) ml
  have full : R = ⊤ := by
    apply top_unique
    unfold Transverse at span
    rw [← span]
    apply Submodule.span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨mj,Set.insert_subset_iff.mpr ⟨mk,Set.singleton_subset_iff.mpr mn⟩⟩
  have sur : Function.Surjective g.linear := LinearMap.range_eq_top.mp full
  exact g.linear_bijective_iff.mp ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩

/-- A noncollinear fixed triple allows the singular frame map to be lifted
to an affine equivalence without moving any of its zero-height vertices. -/
theorem of_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    {h : Fin 6 → ℝ} (ker : kernel (changed p b d v w) h)
    (f : Space →ᵃ[ℝ] Space) (n : Space)
    {P : Fin 6 → Space} (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse P n i j k) (plane : InPlane P i j k l) :
    ∃ e : Space ≃ᵃ[ℝ] Space, ∀ r, e (modelSpaceVertex p v w r) = P r + h r • n := by
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd ker
  let L := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n
  let g := f + L.toAffineMap.comp a
  have eq (r) : g (modelSpaceVertex p v w r) = P r + h r • n := by
    change f (modelSpaceVertex p v w r) + a (modelSpaceVertex p v w r) • n = _
    rw [proj,ha]
  exact ⟨AffineEquiv.ofBijective (invertible_lift hi hj hk hl span plane g eq),eq⟩

/-- The actual signed columns, with positive coefficients at distinct labels.
Signs are represented by nonzero reals. Only the half-line matters. -/
structure Dependence (f : Fin 6 → ℝ × ℝ) (sg : Fin 6 → ℝ) (u v w : Fin 6) where
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  a : ℝ
  b : ℝ
  c : ℝ
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  su : sg u ≠ 0
  sv : sg v ≠ 0
  sw : sg w ≠ 0
  relation : (a * sg u) • (orient u • f u) +
    (b * sg v) • (orient v • f v) + (c * sg w) • (orient w • f w) = 0

namespace Dependence
variable {f : Fin 6 → ℝ × ℝ} {sg : Fin 6 → ℝ} {u v w : Fin 6}
    (d : Dependence f sg u v w)

def height (i : Fin 6) :=
  if i = u then d.a * sg i else if i = v then d.b * sg i else if i = w then d.c * sg i else 0

theorem support (i : Fin 6) (hu : i ≠ u) (hv : i ≠ v) (hw : i ≠ w) : d.height i = 0 := by
  simp [height,hu,hv,hw]

theorem at_u : d.height u = d.a * sg u := by simp [height]
theorem at_v : d.height v = d.b * sg v := by simp [height,d.uv.symm]
theorem at_w : d.height w = d.c * sg w := by simp [height,d.uw.symm,d.vw.symm]

theorem ne_u : d.height u ≠ 0 := by rw [d.at_u]; exact mul_ne_zero d.pa.ne' d.su
theorem ne_v : d.height v ≠ 0 := by rw [d.at_v]; exact mul_ne_zero d.pb.ne' d.sv
theorem ne_w : d.height w ≠ 0 := by rw [d.at_w]; exact mul_ne_zero d.pc.ne' d.sw

theorem same_sign (i : Fin 6) (h : d.height i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ d.height i = r * sg i := by
  by_cases hu : i = u
  · subst i; exact ⟨_, d.pa, d.at_u⟩
  by_cases hv : i = v
  · subst i; exact ⟨_, d.pb, d.at_v⟩
  by_cases hw : i = w
  · subst i; exact ⟨_, d.pc, d.at_w⟩
  exact (h (d.support i hu hv hw)).elim

private theorem row_three (r : Fin 6 → ℝ) :
    row r d.height = d.a * sg u * (orient u * r u) +
      d.b * sg v * (orient v * r v) + d.c * sg w * (orient w * r w) := by
  rw [row_sum, ← Finset.sum_subset (Finset.subset_univ ({u,v,w} : Finset (Fin 6)))]
  · rw [Finset.sum_insert (by simp [d.uv, d.uw]), Finset.sum_pair d.vw,
        d.at_u, d.at_v, d.at_w, add_assoc]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [d.support i hi.1 hi.2.1 hi.2.2, zero_mul]

theorem kernel : Model.kernel f d.height := by
  rw [Model.kernel, d.row_three, d.row_three]
  exact ⟨congrArg Prod.fst d.relation, congrArg Prod.snd d.relation⟩

end Dependence

end
end Tame.Lift
end

/-! ## ArcAxes -/
section

/-!
# Coordinates inside a plane

A lateral coordinate that is nonconstant on the plane cuts the
two-dimensional kernel down to the given chord direction. This
also gives uniqueness of the three coordinates used to lift an arc.
-/
namespace Tame.Arc

open Set in
theorem plane_through_pair (u v : Space) :
    ∃ G : Space →ₗ[ℝ] ℝ, G ≠ 0 ∧ G u = 0 ∧ G v = 0 := by
  let w : Bool → Space := fun i => if i then u else v
  let M := Submodule.span ℝ (range w)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v := w) eq
    norm_num [Space, finrank_euclideanSpace] at dim
  obtain ⟨G, gn, sub⟩ := M.exists_le_ker_of_lt_top proper
  exact ⟨G, gn, sub (Submodule.subset_span ⟨true,rfl⟩),
    sub (Submodule.subset_span ⟨false,rfl⟩)⟩

theorem plane_rank {H : Space →ₗ[ℝ] ℝ} (nh : H ≠ 0) : Module.finrank ℝ H.ker = 2 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero nh
  rw [finrank_euclideanSpace_fin] at h
  exact Nat.add_right_cancel (show Module.finrank ℝ H.ker + 1 = 2 + 1 from h)

/-- Two independent directions in a plane already generate its kernel. -/
theorem plane_basis {H : Space →ₗ[ℝ] ℝ} {u v : Space}
    (nh : H ≠ 0) (hu : H u = 0) (hv : H v = 0) (nz : u ≠ 0)
    (off : v ∉ Submodule.span ℝ {u}) : Submodule.span ℝ {u,v} = H.ker := by
  have sub : Submodule.span ℝ {u,v} ≤ H.ker :=
    Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hu,Set.singleton_subset_iff.mpr hv⟩)
  apply Submodule.eq_of_le_of_finrank_le sub
  rw [plane_rank nh]
  have lt : Submodule.span ℝ {u} < Submodule.span ℝ {u,v} :=
    lt_of_le_not_ge (Submodule.span_mono (by simp))
      fun h => off (h (Submodule.subset_span (by simp)))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rwa [finrank_span_singleton nz] at dim

theorem off_span {u v : Space} (F : Space →ₗ[ℝ] ℝ) (fu : F u = 0) (fv : F v ≠ 0) :
    v ∉ Submodule.span ℝ {u} := by
  intro mem
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp mem
  simp [fu] at fv

/-- A subspace containing these two directions and one transverse vector is all of space. -/
theorem span_with_normal {W : Submodule ℝ Space} {H : Space →ₗ[ℝ] ℝ} {n u v : Space}
    (hn : H n ≠ 0) (hu : H u = 0) (hv : H v = 0) (nz : u ≠ 0)
    (off : v ∉ Submodule.span ℝ {u}) (nW : n ∈ W) (uW : u ∈ W) (vW : v ∈ W) : W = ⊤ := by
  have nh : H ≠ 0 := fun e => hn (by rw [e]; rfl)
  apply top_unique
  rw [← H.span_singleton_sup_ker_eq_top hn,← plane_basis nh hu hv nz off]
  exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr nW))
    (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨uW,Set.singleton_subset_iff.mpr vW⟩))

theorem span_triangle {E F G M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (he : H E = d) (hf : H F = d) (hg : H G = d) (off : H M ≠ d)
    (ne : G ≠ F) (non : E-F ∉ Submodule.span ℝ {G-F}) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let W := Submodule.span ℝ {M-E,F-E,G-E}
  have f : F-E ∈ W := Submodule.subset_span (by simp)
  have g : G-E ∈ W := Submodule.subset_span (by simp)
  refine span_with_normal (H := H) (n := M-E) (by simpa [he] using sub_ne_zero.mpr off)
    (by simp [hf,hg]) (by simp [he,hf]) (sub_ne_zero.mpr ne) non
    (Submodule.subset_span (by simp)) ?_ ?_
  · simpa using W.sub_mem g f
  simpa using W.neg_mem f

theorem lateral_zero {H X : Space →ₗ[ℝ] ℝ} {v t y : Space}
    (nh : H ≠ 0) (hv : H v = 0) (nv : v ≠ 0) (xv : X v = 0)
    (ht : H t = 0) (xt : X t ≠ 0) (hy : H y = 0) (xy : X y = 0) :
    y ∈ Submodule.span ℝ {v} := by
  have sub : Submodule.span ℝ {v} ≤ H.ker ⊓ X.ker :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hv,xv⟩)
  have strict : H.ker ⊓ X.ker < H.ker :=
    lt_of_le_not_ge inf_le_left fun h => xt (h (show t ∈ H.ker from ht)).2
  have dim := Submodule.finrank_lt_finrank_of_lt strict
  rw [plane_rank nh] at dim
  rw [Submodule.eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton nv]; exact Nat.le_of_lt_succ dim)]
  exact ⟨hy,xy⟩

theorem normal_axes {H : Space →ₗ[ℝ] ℝ} {D : Space} (hn : H ≠ 0) (hd : D ≠ 0)
    (hz : H D = 0) :
    ∃ F X : Space →L[ℝ] ℝ, F D = 1 ∧ X D = 0 ∧
      ∃ Y : Space, H Y = 0 ∧ F Y = 0 ∧ X Y = 1 := by
  have plane := plane_rank hn
  have lt : Submodule.span ℝ {D} < H.ker := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) ?_
    intro e
    rw [← e,finrank_span_singleton hd] at plane
    contradiction
  obtain ⟨Y,hy,off⟩ := Set.not_subset.mp (show ¬ (H.ker : Set Space) ⊆
    (Submodule.span ℝ {D} : Set Space) from lt.not_ge)
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  obtain ⟨b,hb,eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem off inferInstance
  have zero : b D = 0 := by
    have h : b D ∈ Submodule.map b (Submodule.span ℝ {D}) :=
      ⟨D,Submodule.subset_span (Set.mem_singleton _),rfl⟩
    rw [eq] at h
    exact h
  let x := (b Y)⁻¹ • b
  have xu : x D = 0 := by simp [x,zero]
  have xt : x Y = 1 := by simp [x,hb]
  let l := a - a Y • x
  have lu : l D = 1 := by simp [l,xu,ha]
  have lt : l Y = 0 := by simp [l,xt]
  exact ⟨⟨l,l.continuous_of_finiteDimensional⟩,⟨x,x.continuous_of_finiteDimensional⟩,
    lu,xu,Y,hy,lt,xt⟩

theorem separate_axes {H X F : Space →ₗ[ℝ] ℝ} {v t : Space}
    (nh : H ≠ 0) (hv : H v = 0) (ht : H t = 0) (xv : X v = 0)
    (xt : X t ≠ 0) (fv : F v ≠ 0) :
    ∀ x y : Space, F x = F y → X x = X y → H x = H y → x = y := by
  intro x y f a h
  have nv : v ≠ 0 := fun e => fv (by rw [e,map_zero])
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
    (lateral_zero (X := X) (y := x-y) nh hv nv xv ht xt
      (by rw [map_sub,h,sub_self]) (by rw [map_sub,a,sub_self]))
  have eq := congrArg F hr
  rw [map_smul,smul_eq_mul,map_sub,f,sub_self] at eq
  exact sub_eq_zero.mp (by rw [← hr,(mul_eq_zero.mp eq).resolve_right fv,zero_smul])

theorem axes {H X F : Space →ₗ[ℝ] ℝ} {v t : Space}
    (nh : H ≠ 0) (hv : H v = 0) (ht : H t = 0)
    (xv : X v = 0) (xt : 0 < X t) (fv : F v = 1) :
    ∃ n : Space, H n = 1 ∧ X n = 0 ∧ F n = 0 ∧
      (∀ x y : Space, F x = F y → X x = X y → H x = H y → x = y) := by
  obtain ⟨p, hp⟩ : ∃ p : Space, H p ≠ 0 := by
    by_contra! h
    exact nh (by ext p; exact h p)
  let z := (H p)⁻¹ • p
  have hz : H z = 1 := by simp only [z,map_smul,smul_eq_mul,inv_mul_cancel₀ hp]
  let w := z - (X z / X t) • t
  have hw : H w = 1 := by simp [w,hz,ht]
  have xw : X w = 0 := by
    simp only [w,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ xt.ne',sub_self]
  let n := w - F w • v
  have hn : H n = 1 := by simp [n,hw,hv]
  have xn : X n = 0 := by simp [n,xw,xv]
  have fn : F n = 0 := by simp [n,fv]
  exact ⟨n,hn,xn,fn,separate_axes nh hv ht xv xt.ne' (fv ▸ one_ne_zero)⟩

end Tame.Arc
end

/-! ## Tame.ImageSpan -/
section

/-! # Four vertices determine the affine span after projection -/

namespace Tame.Lift
open Model
noncomputable section

/-- Applying an affine functional commutes with interpolation in the frame. -/
theorem frame_functional (g : Space →ᵃ[ℝ] ℝ) (A U W Z : Space) (p : ℝ) (q : Point) :
    frameMap (g A) (g U) (g W) (g Z) p (toSpace q) = g (frameMap A U W Z p (toSpace q)) := by
  have rel (x : Space) : g x - g A = g.linear (x-A) := (g.linear_apply_vsub x A).symm
  apply (sub_left_inj (a := g A)).mp
  conv_rhs => rw [rel, frameMap_relative]
  rw [frameMap_relative]
  simp only [map_add, map_smul, map_sub, rel]

theorem affine_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (g : Space →ᵃ[ℝ] ℝ) :
    kernel (changed p b d v w) (fun r => g (modelSpaceVertex p v w r)) := by
  have eval (q : Point) : frame p (fun r => g (modelSpaceVertex p v w r)) q = g (toSpace q) := by
    let x := modelSpaceVertex p v w
    refine (frame_functional g (x 4) (x 1) (x 3) (x 2) p q).trans (congrArg g ?_)
    change frameMap (toSpace (0,0,1)) (toSpace (0,0,-1))
      (toSpace (1,-p,0)) (toSpace (1,1-p,0)) p (toSpace q) = _
    rw [frameMap_apply]
    apply PiLp.ext
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    norm_num [toSpace,-mul_eq_zero]
    ring
  exact (kernel_iff_frame p b d hb hd v w _).mpr ⟨eval v,eval w⟩

/-- Under any affine projection, membership of four vertices in an affine
subspace forces the two remaining vertices to belong to the same subspace. -/
theorem image_span {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w))
    (f : Space →ᵃ[ℝ] Space) {P : Fin 6 → Space}
    (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    {i j : Fin 6} (hij : i < j) (A : Space) (M : Submodule ℝ Space)
    (four : ∀ k, k ≠ i → k ≠ j → P k - A ∈ M) :
    ∀ k, P k - A ∈ M := by
  intro k
  apply (Submodule.Quotient.mk_eq_zero M).mp
  change M.mkQ (P k - A) = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  let L := φ.comp M.mkQ
  let g := L.toAffineMap.comp (f - AffineMap.const ℝ Space A)
  have eq (r) : g (modelSpaceVertex p v w r) = φ (M.mkQ (P r - A)) := by
    change φ (M.mkQ (f (modelSpaceVertex p v w r) - A)) = _
    rw [proj]
  rw [← eq]
  apply sec.kernel_pair (affine_kernel hb hd g) hij _ k
  intro r ri rj
  rw [eq]
  have hr : M.mkQ (P r - A) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (four r ri rj)
  rw [hr, map_zero]

theorem axis_of_failure {P : Fin 6 → Space} (inj : Function.Injective P)
    {H : Space →ₗ[ℝ] ℝ} {n : Space} (hn : H n = 1)
    {a : ℝ} (hp : ∀ i, H (P i) = a) {i j k : Fin 6} (ij : i ≠ j)
    (fail : ¬ Transverse P n i j k) :
    P k - P i ∈ Submodule.span ℝ {P j - P i} := by
  by_contra off
  apply fail
  refine Arc.span_with_normal (hn.trans_ne one_ne_zero) (by simp [hp]) (by simp [hp])
    (sub_ne_zero.mpr (inj.ne ij.symm)) off ?_ ?_ ?_ <;> exact Submodule.subset_span (by simp)

/-- If the fixed triple is collinear, exchanging any one vertex for a
different label yields a triple spanning the image plane. -/
theorem exchange_transverse {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w))
    (f : Space →ᵃ[ℝ] Space) {P : Fin 6 → Space}
    (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    (inj : Function.Injective P) {H : Space →ₗ[ℝ] ℝ} {n : Space} (hn : H n = 1)
    {a : ℝ} (hp : ∀ i, H (P i) = a) (someSpan : ∃ x y z, Transverse P n x y z)
    {i j k l : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (fail : ¬ Transverse P n i j k) :
    Transverse P n i j l := by
  by_contra fail'
  let M := Submodule.span ℝ {P j - P i, P k - P i, n}
  have mj : P j - P i ∈ M := Submodule.subset_span (by simp)
  have mk : P k - P i ∈ M := Submodule.subset_span (by simp)
  have mn : n ∈ M := Submodule.subset_span (by simp)
  have ml : P l - P i ∈ M :=
    (Submodule.span_singleton_le_iff_mem _ M).mpr mj (axis_of_failure inj hn hp ij fail')
  let S : Finset (Fin 6) := {i,j,k,l}
  have card : Sᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    simp [S,ij,ik,il,jk,jl,kl]
  obtain ⟨r,s,rs,comp⟩ := Finset.card_eq_two.mp card
  have four (x : Fin 6) (xr : x ≠ r) (xs : x ≠ s) : P x - P i ∈ M := by
    have hx : x ∈ S := by
      by_contra h
      have he := Finset.mem_compl.mpr h
      rw [comp] at he
      simp [xr,xs] at he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [sub_self]
      exact M.zero_mem
    · exact mj
    · exact mk
    · exact ml
  have all (x) : P x - P i ∈ M := by
    rcases rs.lt_or_gt with lt|gt
    · exact image_span hb hd sec f proj lt (P i) M four x
    · exact image_span hb hd sec f proj gt (P i) M (fun t ht hs => four t hs ht) x
  obtain ⟨x,y,z,span⟩ := someSpan
  have sub (u) : P u - P x ∈ M := by simpa using M.sub_mem (all u) (all x)
  apply fail
  apply top_unique
  unfold Transverse at span
  rw [← span]
  apply Submodule.span_le.mpr
  exact Set.insert_subset_iff.mpr ⟨sub y,Set.insert_subset_iff.mpr
    ⟨sub z,Set.singleton_subset_iff.mpr mn⟩⟩

end
end Tame.Lift
end

/-! ## Intrexagon.StrictModel -/
section

/-! # The nine sufficient minors of the two-hit model
In traversal order, every signed volume is the complementary
two-column determinant times −2 after scaling out both positive weights. -/
namespace Tame.Lift
open Model Minor
noncomputable section
variable {p b d : ℝ} {v w : Point}

def ModelCertificate (p : ℝ) (v w : Point) : Prop :=
  Certified (fun r => modelSpaceVertex p v w (cyclicIndex r))

theorem ordered_certificate (hb : 0 < b) (hd : 0 < d)
    (h : Ordered (changed p b d v w)) :
    ModelCertificate p v w := by
  have normalize (i : Fin 6) :
      (changed p b d v w i).1 = (changed p 1 1 v w i).1 / b ∧
      (changed p b d v w i).2 = (changed p 1 1 v w i).2 / d := by
    have base (x s : ℝ) : x / s = x / 1 / s := by rw [div_one]
    have half (x s : ℝ) : x / (2 * s) = x / (2 * 1) / s := by
      rw [mul_one,div_mul_eq_div_div]
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨⟨base _ _, (zero_div _).symm⟩, ⟨half _ _, half _ _⟩, ⟨base _ _, base _ _⟩,
      ⟨base _ _, base _ _⟩, ⟨half _ _, half _ _⟩, ⟨(zero_div _).symm, base _ _⟩⟩
  have h : Ordered (changed p 1 1 v w) := by
    intro i j lt
    have g := h i j lt
    rw [(normalize i).1,(normalize i).2,(normalize j).1,(normalize j).2,div_mul_div_comm,div_mul_div_comm,
      ←sub_div] at g
    simpa only [zero_mul] using (lt_div_iff₀ (mul_pos hb hd)).mp g
  let R := ordinary (fun r => modelSpaceVertex p v w (cyclicIndex r))
  let c := changed p 1 1 v w
  -- Apply the height relation to the affine coordinates of a homogeneous row.
  have row (q : Point) :
      let r := changed p 1 1 q q
      affineRow (toSpace q) =
        (-(r 1).1) • R 1 + (r 2).1 • R 4 + (r 3).1 • R 3 - (r 4).1 • R 0 := by
    intro r
    let x := modelSpaceVertex p q q
    have coord (g : Space →ᵃ[ℝ] ℝ) :
        g (toSpace q) = -(r 1).1 * g (x 1) + (r 2).1 * g (x 2) +
          (r 3).1 * g (x 3) - (r 4).1 * g (x 4) := by
      have e := (affine_kernel (p := p) (v := q) (w := q) one_ne_zero one_ne_zero g).1
      change Model.row (fun i => (r i).1) (fun i => g (x i)) = 0 at e
      have a : (r 0).1 = 1 := div_one _
      have b : (r 5).1 = 0 := rfl
      rw [Model.row, a, b, one_mul, zero_mul, add_zero] at e
      exact (sub_eq_zero.mp e).symm
    apply funext
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    have xyz (i : Fin 3) := coord (EuclideanSpace.projₗ i : Space →ₗ[ℝ] ℝ).toAffineMap
    exact ⟨coord (AffineMap.const ℝ Space 1), xyz 0, xyz 1, xyz 2⟩
  have rel : Expresses R (c 1).1 (c 2).1 (c 3).1 (c 4).1
      (c 1).2 (c 2).2 (c 3).2 (c 4).2 := ⟨row v,row w⟩
  obtain ⟨hl,he,hf,hh,hs,ht,hq,ha,hsf,hth,_⟩ := rel.values
  have n : m R 0 1 3 4 ≠ 0 := by
    rw [four]
    change volume ![1,0,0,1] ![1,0,0,-1] ![1,1,-p,0] ![1,1,1-p,0] ≠ 0
    simp [volume,triple]
    ring_nf
    norm_num
  have ok {x : ℝ} (hx : 0 < x) : 0 < m R 0 1 3 4 * (x * m R 0 1 3 4) := by
    rw [mul_left_comm]
    exact mul_pos hx (mul_self_pos.mpr n)
  left
  refine test_expansion (m R 0 1 3 4) ?_ (ok (h 0 4 (by decide))) (ok (h 0 1 (by decide)))
    (ok (h 0 5 (by decide))) (ok (h 1 4 (by decide))) (ok (h 2 4 (by decide)))
    (ok (h 3 4 (by decide))) (ok (h 4 5 (by decide))) (ok (h 1 2 (by decide))) (ok (h 2 3 (by decide)))
  have left : changed p 1 1 v w 0 = (1,0) := by simp [changed]
  have right : changed p 1 1 v w 5 = (0,1) := by simp [changed]
  simp only [minors,Prod.mk.injEq,left,right,one_mul,zero_mul,mul_one,mul_zero,sub_zero]
  exact ⟨hl,he,rfl,hs,ht,hq,ha,hsf,hth⟩

theorem model_certificate (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) : ModelCertificate p v w := by
  exact ordered_certificate hb hd sec.ordered

end
end Tame.Lift
end

/-! ## Intrexagon.StrictLinear -/
section

/-! # Pulling back the signed test by a homogeneous presentation -/
namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {R S : Rows} {v : Fin 6 → Space}

theorem m_transform (F : Row →ₗ[ℝ] Row) (w : Fin 6 → ℝ)
    (e : ∀ i, R i = w i • F (S i)) (i j k l : Fin 6) :
    m R i j k l = (w i * w j * w k * w l) * (LinearMap.toMatrix' F).det * m S i j k l := by
  let q : Fin 4 → Fin 6 := ![i,j,k,l]
  have a (T : Rows) (x y : Fin 4) : (frame T i j k l)ᵀ x y = T (q y) x := by
    revert y
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have eq : (frame R i j k l)ᵀ = Matrix.of (fun x y =>
      w (q y) * (LinearMap.toMatrix' F * (frame S i j k l)ᵀ) x y) := by
    ext x y
    simp only [a,e,Matrix.of_apply,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul]
    rw [← LinearMap.toMatrix'_mulVec]
    rfl
  rw [m,← det_transpose,eq,det_mul_row,det_mul,det_transpose,Fin.prod_univ_four,← mul_assoc]
  rfl

private theorem same_sign {x y g z d a b : ℝ}
    (k : 0 < a) (l : 0 < b) (e : x = a*d*g) (f : y = b*d*z) (h : 0 < x*y) : 0 < g*z := by
  rw [e,f,show a*d*g*(b*d*z) = a*b*d^2*(g*z) by ring] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem Test.pull (p : Test R) (F : Row →ₗ[ℝ] Row) (w : Fin 6 → ℝ) (v : ∀ i, 0 < w i)
    (e : ∀ i, R i = w i • F (S i)) : Test S := by
  have a (i j k l) : 0 < w i * w j * w k * w l :=
    mul_pos (mul_pos (mul_pos (v i) (v j)) (v k)) (v l)
  have c := m_transform F w e
  have u : base R = (w 1*w 3*w 4*w 5)*(LinearMap.toMatrix' F).det*base S := c 1 3 4 5
  have pos (i j k l) := same_sign (a 1 3 4 5) (a i j k l) u (c i j k l)
  have neg (i j k l) : 0 < base R * (-m R i j k l) → 0 < base S * (-m S i j k l) :=
    same_sign (a 1 3 4 5) (a i j k l) u (by rw [c,mul_neg])
  exact ⟨fun h => p.independent (by rw [u,h,mul_zero]),neg _ _ _ _ p.e,pos _ _ _ _ p.f,
    neg _ _ _ _ p.h,pos _ _ _ _ p.L,neg _ _ _ _ p.s,neg _ _ _ _ p.t,pos _ _ _ _ p.q,
    pos _ _ _ _ p.r,neg _ _ _ _ p.st,neg _ _ _ _ p.tq⟩

end
end Tame.Minor
end

/-! ## Intrexagon.StrictAffine -/
section

/-! # Strict signs are invariant under affine equivalence -/
namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {v : Fin 6 → Space}

/-- Split off the homogeneous weight. The other three coordinates form a spatial point. -/
def encode : (ℝ × Space) ≃ₗ[ℝ] Row :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearEquiv).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ))

def decode : Row →ₗ[ℝ] (ℝ × Space) := encode.symm.toLinearMap

theorem decode_row (p : Space) : decode (affineRow p) = (1,p) := by
  refine Prod.ext rfl (PiLp.ext ?_)
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,rfl⟩

def homogenize (E : Space ≃ᵃ[ℝ] Space) : (ℝ × Space) →ₗ[ℝ] (ℝ × Space) :=
  let weight := LinearMap.fst ℝ ℝ Space
  weight.prod (E.linear.toLinearMap.comp (LinearMap.snd ℝ ℝ Space) + weight.smulRight (E 0))

theorem homogeneous (E : Space ≃ᵃ[ℝ] Space) (x : Space) :
    homogenize E (1,x) = (1,E x) := by
  refine Prod.ext rfl ?_
  change E.linear x + (1:ℝ) • E 0 = E x
  simpa using (E.map_vadd (0:Space) x).symm

theorem Test.affine (h : Test (ordinary v)) (E : Space ≃ᵃ[ℝ] Space) :
    Test (ordinary (E ∘ v)) := by
  refine h.pull (encode.toLinearMap.comp ((homogenize E.symm).comp decode)) (fun _ => 1) (fun _ => one_pos) ?_
  intro i
  simp only [one_smul,ordinary,Function.comp_apply,LinearMap.comp_apply,decode_row,homogeneous,
    AffineEquiv.symm_apply_apply]
  exact encode.symm_apply_eq.mp (decode_row _)

theorem Certified.affine (h : Certified v) (E : Space ≃ᵃ[ℝ] Space) : Certified (E ∘ v) := by
  rcases h with t|t
  · exact Or.inl (t.affine E)
  exact Or.inr (t.affine E)

end
end Tame.Minor
end

/-! ## Intrexagon.StrictOrder -/
section

/-! # Two tested starts cover every cyclic start in either direction -/
namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {R : Rows} {v : Fin 6 → Space} {K : Knot}

private theorem turn (a b c d : Fin 6) : m R b c d a = -m R a b c d := by
  have e : frame R b c d a = (frame R a b c d).submatrix (finRotate 4) id := by
    apply Matrix.ext
    intro i
    apply congrFun
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [m,e,Matrix.det_permute,sign_finRotate]
  norm_num [m]

private theorem mirror (a b c d : Fin 6) : m R d c b a = m R a b c d := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have e : frame R d c b a = (frame R a b c d).submatrix σ id := by
    apply Matrix.ext
    intro i
    apply congrFun
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [m,e,Matrix.det_permute]
  norm_num [m,σ,Equiv.Perm.sign_swap']

/-- Cycling the first two rows to the end preserves orientation.
Reflection reads off the first three coefficients of the first row. -/
theorem Test.reindex (u : Test R) :
    Test (fun i => R (i+2)) ∧ Test (fun i => R (-1-i)) := by
  constructor
  · refine test_expansion (base R) ?_ u.f u.tq u.st u.h (mul_self_pos.mpr u.independent)
      u.L u.e u.q u.r
    have two (a b c d) : m R c d a b = m R a b c d := by
      rw [turn,turn,neg_neg]
    have once (a b c d) : -m R b c d a = m R a b c d := neg_eq_iff_eq_neg.mpr (turn ..)
    simp only [minors,base,Prod.mk.injEq]
    exact ⟨two ..,congrArg Neg.neg (two ..),turn ..,congrArg Neg.neg (two ..),
      once ..,two ..,turn ..,once ..,once ..⟩
  obtain ⟨x,z,w,a,e,f,h,l,rel,px,pz,pw,_⟩ := u.relations
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ew,ez,ex⟩ := rel.values
  refine test_expansion (base R) (a:=m R 0 1 2 4) (s:=-m R 0 1 2 3) (t:=-m R 0 2 3 4)
    ?_ ?_ u.tq u.q ?_ ?_ u.L u.r u.st u.e
  · simp only [minors,base,Prod.mk.injEq]
    exact ⟨mirror ..,congrArg Neg.neg (mirror ..),mirror ..,congrArg Neg.neg (mirror ..),
      congrArg Neg.neg (mirror ..),mirror ..,mirror ..,congrArg Neg.neg (mirror ..),
      congrArg Neg.neg (mirror ..)⟩
  · rw [ew,mul_left_comm]; exact mul_pos pw u.L
  · rw [ez,mul_left_comm]; exact mul_pos pz u.L
  · rw [ex,mul_left_comm]; exact mul_pos px u.L

theorem Certified.one (u : Certified v) : Certified (shift v 1) := by
  rcases u with p|p
  · right
    have e : ordinary (shift (shift v 1) 1) = fun i => ordinary v (i+2) := by
      funext i
      simp only [ordinary,Function.comp_apply,shift]
      congr 2
      abel
    rw [e]
    exact p.reindex.1
  exact Or.inl p

theorem Certified.rotate (u : Certified v) (k : Fin 6) : Certified (fun i => v (i+k)) := by
  induction k using Fin.induction with
  | zero => simpa using u
  | succ i ih =>
    have a : shift (fun j => v (j+i.castSucc)) 1 = fun j => v (j+i.succ) := by
      funext j
      simp only [shift,add_assoc,add_comm (1 : Fin 6),Fin.coeSucc_eq_succ]
    exact a ▸ ih.one

theorem Certified.reverse (u : Certified v) : Certified (fun i => v (-i)) := by
  rcases u with p|p
  · right
    have e : ordinary (shift (fun i => v (-i)) 1) = fun i => ordinary v (-1-i) := by
      funext i
      simp only [ordinary,Function.comp_apply,shift]
      congr 2
      abel
    rw [e]
    exact p.reindex.2
  left
  have e : ordinary (fun i => v (-i)) = fun i => ordinary (shift v 1) (-1-i) := by
    funext i
    simp only [ordinary,Function.comp_apply,shift]
    congr 2
    abel
  rw [e]
  exact p.reindex.2

theorem of_cyclic (K : Knot) (t : Fin 6 → ℝ) (asc : StrictMono t) (span : t 5 < t 0 + 1)
    (h : Certified (K.curve ∘ t)) : HasCertificate K := by
  obtain ⟨u,k,sorted,bounds,vertices⟩ := normalize_turn K t asc span
  exact ⟨u,sorted,bounds,vertices.symm ▸ h.rotate k⟩

end
end Tame.Minor
end

/-! ## Tame.Stability -/
section
/-! Embedded polygon stability. Adapted from Fixed_Return: Trefoil/Ambient,
Trefoil/Stability, Trefoil/Interpolation and EmbeddedHexagonMotion.
The time domain and ambient isotopy agree with Tame.Statement. -/
namespace Tame
open Set Filter
open scoped Topology NNReal

theorem AmbientIsotopic.refl (S : Set Space) : AmbientIsotopic S S :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd, fun _ => rfl, by simp⟩

theorem AmbientIsotopic.symm {S T : Set Space} (h : AmbientIsotopic S T) : AmbientIsotopic T S := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  refine ⟨fun t => (F t).symm,hi,hf,?_,?_⟩
  · intro x
    apply (F 0).injective
    simpa using (h₀ x).symm
  · rw [← h₁, Set.image_image]; simp

theorem AmbientIsotopic.trans {S T U : Set Space} (h : AmbientIsotopic S T)
    (k : AmbientIsotopic T U) : AmbientIsotopic S U := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  obtain ⟨G,hg,hj,g₀,g₁⟩ := k
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf),
    hi.comp (continuous_fst.prodMk hj), ?_, ?_⟩
  · intro x; exact (congrArg _ (h₀ x)).trans (g₀ x)
  · exact (Set.image_image (⇑(G ⟨1,by constructor <;> norm_num⟩)) (⇑(F ⟨1,by constructor <;> norm_num⟩)) S).symm.trans ((congrArg _ h₁).trans g₁)

def AmbientIsotopicFixing (fixed S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H 0 x = x) ∧
    (∀ t x, x ∈ fixed → H t x = x) ∧
    H 1 '' S = T

theorem AmbientIsotopicFixing.forget {fixed S T : Set Space}
    (h : AmbientIsotopicFixing fixed S T) : AmbientIsotopic S T := by
  obtain ⟨H, forward, inverse, start, _, finish⟩ := h
  exact ⟨H, forward, inverse, start, finish⟩

theorem continuous_fixed {B E : Type*} [TopologicalSpace B] [MetricSpace E] [CompleteSpace E]
    [Nonempty E] (f : B → E → E) {c : ℝ≥0} (hc : ∀ b, ContractingWith c (f b))
    (hb : ∀ x, Continuous (fun b => f b x)) :
    Continuous fun b => (hc b).fixedPoint (f b) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let x := (hc z).fixedPoint (f z)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun b => dist x (f b x) / (1-(c:ℝ)))
  · intro b
    rw [dist_comm]
    exact (hc b).dist_fixedPoint_le x
  · have e : f z x = x := (hc z).fixedPoint_isFixedPt.eq
    exact ((continuous_const.dist (hb x)).div_const _).tendsto' z _ (by simp [e])

theorem small_displacement_motion {d : Space → Space} {c : ℝ≥0} (hc : c < 1)
    (hd : LipschitzWith c d) : ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    ∀ t x, H t x=x+(t:ℝ) • d x := by
  let F (t : Time) (x : Space) := x + (t:ℝ) • d x
  let f (z : Time × Space) (x : Space) := z.2 - (z.1:ℝ) • d x
  have contr (z : Time × Space) : ContractingWith c (f z) := by
    refine ⟨hc,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    calc
      dist (f z x) (f z y) = ‖(z.1:ℝ)‖ * dist (d x) (d y) := by
        simp [f,dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub,norm_smul,norm_sub_rev]
      _ ≤ 1 * dist (d x) (d y) :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs, abs_of_nonneg z.1.2.1] using z.1.2.2) dist_nonneg
      _ ≤ _ := by simpa using hd.dist_le_mul x y
  let inv (z : Time × Space) := (contr z).fixedPoint (f z)
  have fixed (z : Time × Space) : f z (inv z) = inv z := (contr z).fixedPoint_isFixedPt.eq
  have ci : Continuous inv := continuous_fixed f contr (fun _ => by dsimp [f]; fun_prop)
  have cf : Continuous (fun z : Time × Space => F z.1 z.2) := by
    have := hd.continuous
    dsimp [F]; fun_prop
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := F t
    invFun := fun y => inv (t,y)
    left_inv := fun x => ((contr (t,F t x)).fixedPoint_unique (x := x) (by simp [f,F,Function.IsFixedPt])).symm
    right_inv := fun y => by
      have e := fixed (t,y)
      change y - (t:ℝ) • d (inv (t,y)) = inv (t,y) at e
      exact (eq_add_of_sub_eq e).symm
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  exact ⟨H,cf,ci,fun _ _ => rfl⟩

theorem small_displacement_fixing {d : Space → Space} {c : ℝ≥0} (hc : c < 1)
    (hd : LipschitzWith c d) (S fixedSet : Set Space) (zeros : ∀ x ∈ fixedSet, d x = 0) :
    AmbientIsotopicFixing fixedSet S ((fun x => x + d x) '' S) := by
  obtain ⟨H,cf,ci,eq⟩ := small_displacement_motion hc hd
  refine ⟨H,cf,ci,?_,?_,?_⟩
  · intro x; simp [eq]
  · intro t x hx; simp [eq,zeros x hx]
  · have last : ⇑(H ⟨1,by constructor <;> norm_num⟩)=(fun x => x+d x) := by funext x; simp [eq]
    exact congrArg (fun e : Space → Space => e '' S) last

namespace Interpolation
def indicator (a z : Fin 6) : ℝ := if a=z then 1 else 0
end Interpolation
open Interpolation
theorem hexagon_stability_of_weights (V : Fin 6 → Space) (emb : Function.Injective (polygonMap V))
    (weights : ∀ a : Fin 6, ∃ (C : ℝ≥0) (w : Space → ℝ), LipschitzWith C w ∧
      ∀ (i : Fin 6) (s : Ico (0:ℝ) 1), w (polygonMap V (i,s)) =
        (1-s.val)*indicator a i+s.val*indicator a (i+1)) :
    ∀ᶠ w : Fin 6 → Space in 𝓝 V, Function.Injective (polygonMap w) ∧
      AmbientIsotopic (range (polygonMap V)) (range (polygonMap w)) := by
  classical
  choose C u hu values using weights
  let cost (w : Fin 6 → Space) : ℝ≥0 := ∑ i, C i * ‖w i - V i‖₊
  have hc : Continuous cost := by dsimp [cost]; fun_prop
  have zero : cost V = 0 := by simp [cost]
  have small : ∀ᶠ w in 𝓝 V, cost w < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp [zero])
  filter_upwards [small] with w hw
  let d (x : Space) : Space := ∑ i, u i x • (w i - V i)
  have hd : LipschitzWith (cost w) d := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,d,← Finset.sum_sub_distrib,← sub_smul]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ i, ((C i : ℝ) * ‖x-y‖) * ‖w i - V i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [dist_eq_norm] using (hu i).dist_le_mul x y
      _ = _ := by simp [cost,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; exact mul_right_comm ..
  have endpoint (q : Fin 6 × Ico (0:ℝ) 1) :
      polygonMap V q + d (polygonMap V q) = polygonMap w q := by
    obtain ⟨i,s⟩ := q
    have select (k : Fin 6) : ∑ a, indicator a k • (w a-V a) = w k-V k := by
      simp [Interpolation.indicator,ite_smul]
    have de : d (polygonMap V (i,s)) =
        (1-s.val) • (w i - V i) + s.val • (w (i+1) - V (i+1)) := by
      simp only [d,values,add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum]
      exact congrArg₂ (· + ·) (congrArg _ (select i)) (congrArg _ (select (i+1)))
    rw [de]
    simp only [polygonMap,edge,smul_sub]
    rw [add_add_add_comm,add_sub_cancel,add_sub_cancel]
  obtain ⟨H,cf,ci,eq⟩ := small_displacement_motion hw hd
  have ends : H 1 ∘ polygonMap V = polygonMap w := by
    funext q
    simpa only [Function.comp_apply,eq,Icc.coe_one,one_smul] using endpoint q
  rw [←ends,range_comp]
  exact ⟨(H 1).injective.comp emb,H,cf,ci,fun x => by simp [eq],rfl⟩

noncomputable section

private noncomputable def weight (h : Fin 6 → ℝ) (i : Fin 6) (s : ℝ) : ℝ :=
  (1-s)*h i+s*h (i+1)

private theorem ratio_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f g : X → ℝ) (cf : Continuous f) (cg : Continuous g) (pos : ∀ x, 0<g x) :
    ∃ C : ℝ≥0, ∀ x, f x ≤ C*g x := by
  obtain ⟨a,_,greatest⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set X).Nonempty)
    (cf.div cg (fun x => (pos x).ne')).continuousOn
  refine ⟨Real.toNNReal (f a/g a),fun x => ?_⟩
  apply (div_le_iff₀ (pos x)).mp
  exact (greatest (mem_univ x)).trans (Real.le_coe_toNNReal _)

private noncomputable def canon (i : Fin 6) (s : Time) : Fin 6 × Ico (0:ℝ) 1 :=
  if h : (s:ℝ)<1 then (i,⟨s,s.property.1,h⟩) else (i+1,⟨0,by constructor <;> norm_num⟩)

private theorem canon_eq (v : Fin 6 → Space) (i : Fin 6) (s : Time) :
    polygonMap v (canon i s)=edge (v i) (v (i+1)) s := by
  unfold canon; split_ifs with h
  · rfl
  · rw [le_antisymm s.property.2 (le_of_not_gt h)]; simp [polygonMap,edge]

private theorem corner_bound (h : Fin 6 → ℝ) (v : Fin 6 → Space)
    (emb : Function.Injective (polygonMap v)) (i : Fin 6) :
    ∃ C : ℝ≥0, ∀ s t : Time, |weight h i s-weight h (i+1) t| ≤
      C*dist (edge (v i) (v (i+1)) s) (edge (v (i+1)) (v (i+1+1)) t) := by
  let f (w : Time) := |weight h i w-weight h (i+1) w|
  let g (w : Time) := dist (edge (v i) (v (i+1)) w) (edge (v (i+1)) (v (i+1+1)) w)
  have pos (w : Time) : 0 < g w := by
    apply dist_pos.mpr
    intro e
    have bad := congrArg Prod.fst (emb ((canon_eq v i w).trans
      (e.trans (canon_eq v (i+1) w).symm)))
    simp only [canon] at bad
    split_ifs at bad <;> simp at bad
  obtain ⟨C,bound⟩ := ratio_bound f g (by dsimp [f,weight]; fun_prop)
    (by dsimp [g,edge]; fun_prop) pos
  refine ⟨C,fun s t => ?_⟩
  -- Scaling away from the shared vertex puts both points at the same edge time.
  let k := 1-(s:ℝ)+t
  have a := sub_nonneg.mpr s.property.2
  have b := t.property.1
  let w : Time := ⟨t/k,div_nonneg b (add_nonneg a b),
    div_le_one_of_le₀ (le_add_of_nonneg_left a) (add_nonneg a b)⟩
  have wt : k*w.val = t := by
    rcases eq_or_ne k 0 with e|e
    · rw [e,zero_mul,((add_eq_zero_iff_of_nonneg a b).mp e).2]
    exact mul_div_cancel₀ _ e
  have ws : k*(1-w.val) = 1-s := by rw [mul_sub,mul_one,wt]; exact add_sub_cancel_right _ _
  have scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x y z : X) :
      ((1-s.val) • x + s.val • y) - ((1-t.val) • y + t.val • z) =
        k • (((1-w.val) • x + w.val • y) - ((1-w.val) • y + w.val • z)) := by
    simp only [← AffineMap.lineMap_apply_module]
    rw [← AffineMap.lineMap_apply_one_sub y x,← AffineMap.lineMap_apply_one_sub y x w.val]
    simp only [AffineMap.lineMap_apply_module',add_sub_add_right_eq_sub,smul_sub k,
      smul_smul,wt,ws]
  have num := scale (h i) (h (i+1)) (h (i+1+1))
  simp only [smul_eq_mul] at num
  have den := scale (v i) (v (i+1)) (v (i+1+1))
  have q := bound w
  unfold f g weight edge at q
  unfold weight edge
  rw [dist_eq_norm] at q ⊢
  rw [num,den,abs_mul,norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left q (abs_nonneg _)

private theorem pair_bound (h : Fin 6 → ℝ) (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) (i j : Fin 6) :
    ∃ C : ℝ≥0, ∀ s t : Time, |weight h i s-weight h j t| ≤
      C*dist (edge (v i) (v (i+1)) s) (edge (v j) (v (j+1)) t) := by
  by_cases eq : i=j
  · subst j
    have ne : i+1 ≠ i := fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))
    have nz := dist_pos.mpr ((vertices_distinct emb).ne ne.symm)
    refine ⟨⟨dist (h i) (h (i+1))/dist (v i) (v (i+1)),div_nonneg dist_nonneg nz.le⟩,fun s t => ?_⟩
    have e (u : ℝ) : weight h i u = AffineMap.lineMap (h i) (h (i+1)) u :=
      (AffineMap.lineMap_apply_module (h i) (h (i+1)) u).symm
    rw [← Real.dist_eq,e,e]
    rw [dist_lineMap_lineMap,edge,edge,← AffineMap.lineMap_apply_module,
      ← AffineMap.lineMap_apply_module,dist_lineMap_lineMap,mul_left_comm]
    exact le_of_eq (congrArg _ (div_mul_cancel₀ _ nz.ne').symm)
  by_cases ij : i+1=j
  · subst j; exact corner_bound h v emb i
  by_cases ji : j+1=i
  · subst i; obtain ⟨C,h⟩ := corner_bound h v emb j
    exact ⟨C,fun s t => by rw [abs_sub_comm,dist_comm]; exact h t s⟩
  let f (p : Time × Time) := |weight h i p.1-weight h j p.2|
  let g (p : Time × Time) := dist (edge (v i) (v (i+1)) p.1) (edge (v j) (v (j+1)) p.2)
  have pos (p : Time × Time) : 0<g p := by
    apply dist_pos.mpr; intro meet
    have e := congrArg Prod.fst (emb ((canon_eq v i _).trans (meet.trans (canon_eq v j _).symm)))
    simp only [canon] at e
    split_ifs at e <;> simp only at e <;> first | exact eq e | exact ij e | exact ji e.symm | exact eq (add_right_cancel e)
  obtain ⟨C,h⟩ := ratio_bound f g (by dsimp [f,weight]; fun_prop) (by dsimp [g,edge]; fun_prop) pos
  exact ⟨C,fun s t => h (s,t)⟩

private theorem vertex_weight (h : Fin 6 → ℝ) (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∃ (C : ℝ≥0) (f : Space → ℝ), LipschitzWith C f ∧
      ∀ (i : Fin 6) (s : Ico (0:ℝ) 1), f (polygonMap v (i,s))=weight h i s := by
  classical
  let P := polygonMap v
  let u (x : Space) := if hx : x∈range P then weight h hx.choose.1 hx.choose.2 else 0
  have exactAt (q : Fin 6 × Ico (0:ℝ) 1) : u (P q)=weight h q.1 q.2 := by
    have h := mem_range_self (f:=P) q
    dsimp only [u]; rw [dite_eq_left h,emb h.choose_spec]
  choose c hc using pair_bound h v emb
  let C : ℝ≥0 := Finset.univ.sup (fun ij : Fin 6 × Fin 6 => c ij.1 ij.2)
  have lip : LipschitzOnWith C u (range P) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨⟨i,s⟩,rfl⟩ _ ⟨⟨j,t⟩,rfl⟩
    rw [exactAt,exactAt,Real.dist_eq]
    apply (hc i j ⟨s,s.property.1,s.property.2.le⟩ ⟨t,t.property.1,t.property.2.le⟩).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.le_sup (f:=fun ij : Fin 6 × Fin 6 => c ij.1 ij.2) (Finset.mem_univ (i,j)))) dist_nonneg
  obtain ⟨f,lf,agree⟩ := lip.extend_real
  exact ⟨C,f,lf,fun i s => (agree (mem_range_self (f:=P) (i,s))).symm.trans (exactAt _)⟩

theorem embedded_hexagon_stable (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∀ᶠ w in 𝓝 v, Function.Injective (polygonMap w) ∧
      AmbientIsotopic (range (polygonMap v)) (range (polygonMap w)) := by
  exact hexagon_stability_of_weights v emb fun a => vertex_weight (indicator a) v emb

theorem embedded_hexagon_path (v : Time → Fin 6 → Space) (cv : Continuous v)
    (emb : ∀ t, Function.Injective (polygonMap (v t))) :
    AmbientIsotopic (range (polygonMap (v 0))) (range (polygonMap (v 1))) := by
  let P (t : Time) := range (polygonMap (v t))
  let S := {t : Time | AmbientIsotopic (P 0) (P t)}
  have near (t : Time) : ∀ᶠ s in 𝓝 t, AmbientIsotopic (P t) (P s) :=
    (cv.continuousAt.eventually (embedded_hexagon_stable _ (emb t))).mono (fun _ h => h.2)
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr (fun t yes => (near t).mono (fun _ h => yes.trans h))
  have hc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr (fun t no => (near t).mono (fun _ h yes => no (yes.trans h.symm)))
  have all := (show IsClopen S from ⟨isOpen_compl_iff.mp hc,ho⟩).eq_univ
    (show S.Nonempty from ⟨0,AmbientIsotopic.refl _⟩)
  exact (show (1:Time)∈S by rw [all]; trivial)

theorem TrefoilHexagon.stable {v : Fin 6 → Space} (h : TrefoilHexagon v) :
    ∀ᶠ w in 𝓝 v, TrefoilHexagon w := by
  obtain ⟨emb, m, iso⟩ := h
  filter_upwards [embedded_hexagon_stable v emb] with w hw
  exact ⟨hw.1, m, hw.2.symm.trans iso⟩

/- Linear interpolation of ordered marks, shared by the column and radial motions. -/
namespace Lift.Chamber

def mix (t : Time) (x y : ℝ) := (1 - (t : ℝ)) * x + (t : ℝ) * y

theorem mix_lt (t : Time) {a b c d : ℝ} (ac : a < c) (bd : b < d) :
    mix t a b < mix t c d := by
  unfold mix
  rcases t.property.1.eq_or_lt with e|l
  · simpa [← e] using ac
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left ac.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left bd l)

theorem mix_pos (t : Time) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < mix t x y := by
  simpa [mix] using mix_lt t hx hy

end Lift.Chamber

end
end Tame
end

/-! ## Tame.Affine -/
section
/-! Affine transport, including both chiralities. Adapted from Fixed_Return:
AffineHexagonType and KnotAffineTransport. No analytic assumptions. -/

namespace Tame.AffineHexagon
open Matrix
open Set (Ico Ioi range)
noncomputable section
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private abbrev V := Fin 3 → ℝ
private noncomputable def reflect (m : Bool) : M := diagonal ![1,1,if m then -1 else 1]
private noncomputable def deformable (A : M) : Prop :=
  ∃ (m : Bool) (F : Time → M), Continuous F ∧ F 0=reflect m ∧ F 1=A ∧ ∀ t, (F t).det≠0

private def xz (x z : ℝ) : M :=
  diagonal ![x,1,x] + z • !![0,0,-1; 0,0,0; 1,0,0]
private def yz (y z : ℝ) : M :=
  diagonal ![1,y,y] + z • !![0,0,0; 0,0,-1; 0,1,0]

private theorem diag_path (d : V) (det : (diagonal d).det≠0) : deformable (diagonal d) := by
  have nz (i : Fin 3) : d i≠0 := by
    intro z; apply det; rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) z
  -- Interpolate in two coordinate planes, using the same off-diagonal
  -- entry to keep both pairs nonsingular. Only the last scale needs a sign.
  let k := d 2 / (d 0 * d 1)
  have kn : k ≠ 0 := div_ne_zero (nz _) (mul_ne_zero (nz _) (nz _))
  let m := decide (k<0)
  let a (i : Fin 3) (t : Time) := 1-(t:ℝ)+t*d i
  let z (t : Time) := (t:ℝ)*(1-t)
  let c (t : Time) := (1-(t:ℝ))*(if m then -1 else 1 : ℝ) + t*k
  let F (t : Time) : M := xz (a 0 t) (z t) * yz (a 1 t) (z t) * diagonal ![1,1,c t]
  have pair (t : Time) (i : Fin 3) : (a i t)^2 + (z t)^2 ≠ 0 := by
    intro e
    obtain ⟨u,v⟩ := sq_add_sq_eq_zero.mp e
    rcases mul_eq_zero.mp v with b|b
    · simp [a,b] at u
    · simp [a,(sub_eq_zero.mp b).symm,nz] at u
  refine ⟨m,F,?_,?_,?_,?_⟩
  · have ha (i) : Continuous (a i) := by unfold a; fun_prop
    have hz : Continuous z := by unfold z; fun_prop
    have hc : Continuous c := by unfold c; fun_prop
    have diag {u v w : Time → ℝ} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
        Continuous (fun t => diagonal (![u t,v t,w t] : V)) := by
      apply Continuous.matrix_diagonal
      apply continuous_pi
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      exact ⟨hu,hv,hw⟩
    exact (((diag (ha 0) continuous_const (ha 0)).add (hz.smul continuous_const)).mul
      ((diag continuous_const (ha 1) (ha 1)).add (hz.smul continuous_const))).mul
        (diag continuous_const continuous_const hc)
  · simp only [F,show z 0 = 0 by simp [z],xz,yz,zero_smul,add_zero,
      diagonal_mul_diagonal,reflect]
    apply congrArg Matrix.diagonal
    apply funext; simp [Fin.forall_fin_succ,a,c]
  · have h : c 1 = k := by simp [c]
    have e : d 0*d 1*k = d 2 := mul_div_cancel₀ _ (mul_ne_zero (nz _) (nz _))
    simp only [F,show z 1 = 0 by simp [z],xz,yz,zero_smul,add_zero,
      diagonal_mul_diagonal,h]
    apply congrArg Matrix.diagonal
    apply funext; simp [Fin.forall_fin_succ,a,e]
  intro t
  have cn : c t ≠ 0 := by
    have step (U : Set ℝ) (q : Convex ℝ U) (i : (if m then -1 else 1 : ℝ) ∈ U)
        (j : k ∈ U) : c t ∈ U :=
      q i j (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
    rcases lt_or_gt_of_ne kn with b|b
    · exact (Set.mem_Iio.mp (step _ (convex_Iio 0) (by simp [m,b]) b)).ne
    · exact (Set.mem_Ioi.mp (step _ (convex_Ioi 0) (by simp [m,b.not_gt]) b)).ne'
  have dx (x w : ℝ) : (xz x w).det = x^2+w^2 := by simp [xz,Matrix.det_fin_three,sq]
  have dy (x w : ℝ) : (yz x w).det = x^2+w^2 := by simp [yz,Matrix.det_fin_three,sq]
  simp only [F, det_mul,dx,dy,det_diagonal,Fin.prod_univ_three]
  simpa using mul_ne_zero (mul_ne_zero (pair t 0) (pair t 1)) cn

private theorem reflect_false : reflect false = 1 := by
  rw [reflect,← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  apply funext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨rfl,rfl,rfl⟩

private theorem reflect_sign (m n : Bool) (z : ℝ) :
    (if m then -1 else 1 : ℝ) * (if n then -z else z) =
      if xor m n then -z else z := by cases m <;> cases n <;> simp

private theorem reflect_mul (m n : Bool) : reflect m * reflect n = reflect (xor m n) := by
  rw [reflect,reflect,reflect,diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  apply funext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨one_mul (1:ℝ),one_mul (1:ℝ),reflect_sign m n 1⟩

private theorem matrix_path (A : M) (det : A.det≠0) : deformable A := by
  apply diagonal_transvection_induction_of_det_ne_zero deformable A det diag_path
  · intro s
    refine ⟨false,fun t => transvection s.i s.j ((t:ℝ)*s.c),?_,?_,by simp [TransvectionStruct.toMatrix],?_⟩
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      simp [transvection,Matrix.single]; split_ifs <;> fun_prop
    · simp [reflect_false]
    · intro t; rw [det_transvection_of_ne _ _ s.hij]; norm_num
  · rintro A B _ _ ⟨m,F,cf,f0,f1,fd⟩ ⟨n,G,cg,g0,g1,gd⟩
    refine ⟨xor m n,fun t => F t*G t,cf.mul cg,?_,by change F 1*G 1=_; rw [f1,g1],fun t => ?_⟩
    · change F 0*G 0=_; rw [f0,g0,reflect_mul]
    · change (F t*G t).det≠0; rw [det_mul]; exact mul_ne_zero (fd t) (gd t)

private noncomputable def coord := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

noncomputable def mirrorPoint (m : Bool) (p : Space) : Space :=
  coord.symm (reflect m *ᵥ coord p)

noncomputable def mirrorHomeomorph (m : Bool) : Space ≃ₜ Space :=
  have inv : Function.Involutive (mirrorPoint m) := by
    intro x
    simp [mirrorPoint,mulVec_mulVec,reflect_mul,reflect_false]
  have c : Continuous (mirrorPoint m) :=
    coord.symm.continuous.comp (continuous_const.matrix_mulVec coord.continuous)
  ⟨⟨_,_,inv,inv⟩,c,c⟩

theorem mirror_torus (m n : Bool) :
    mirrorPoint m '' torusTrefoil n=torusTrefoil (xor m n) := by
  rw [torusTrefoil,←Set.range_comp,torusTrefoil]
  apply congrArg range; funext t
  apply PiLp.ext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  simp [reflect,mulVec_diagonal,coord,mirrorPoint,reflect_sign m n]

/-- Affine maps preserve each parametrized edge of the polygon. -/
private theorem polygonMap_map (E : Space →ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    polygonMap (E ∘ v) = E ∘ polygonMap v := by
  funext q
  simp only [polygonMap,Function.comp_apply,edge,← AffineMap.lineMap_apply_module,E.apply_lineMap]

theorem affine_image_type (E : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∃ m, AmbientIsotopic (E '' range (polygonMap v)) (mirrorPoint m '' range (polygonMap v)) := by
  let L := (coord.symm.toLinearEquiv.trans E.linear).trans coord.toLinearEquiv
  let A : M := LinearMap.toMatrix' L.toLinearMap
  have act (p : V) : A *ᵥ p=L p := congrArg (fun f : V →ₗ[ℝ] V => f p) (Matrix.toLin'_toMatrix' L.toLinearMap)
  have inj : Function.Injective A.mulVec := by intro x y eq; exact L.injective ((act x).symm.trans (eq.trans (act y)))
  have det := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  obtain ⟨m,F,cf,start,stop,fd⟩ := matrix_path A (isUnit_iff_ne_zero.mp det)
  let lin (t : Time) := coord.symm.toLinearMap.comp ((F t).mulVecLin.comp coord.toLinearMap)
  let move (t : Time) : Space →ᵃ[ℝ] Space :=
    (AffineEquiv.vaddConst ℝ (t.val • E 0)).toAffineMap.comp (lin t).toAffineMap
  have first (x : Space) : move 0 x=mirrorPoint m x := by
    change coord.symm (F 0 *ᵥ coord x)+(0:ℝ) • E 0=_
    rw [start,zero_smul,add_zero]
    rfl
  have last (x : Space) : move 1 x=E x := by
    change coord.symm (F 1 *ᵥ coord x)+(1:ℝ) • E 0=E x
    rw [stop,act,one_smul]
    change coord.symm (coord (E.linear (coord.symm (coord x))))+E 0=E x
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    simpa using (E.map_vadd' (0:Space) x).symm
  have knots (t : Time) : Function.Injective (polygonMap (move t ∘ v)) := by
    rw [polygonMap_map]
    refine Function.Injective.comp ?_ emb
    intro x y eq
    apply coord.injective
    exact Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fd t)))
        (coord.symm.injective (show lin t x = lin t y from add_right_cancel eq))
  have con : Continuous (fun t : Time => move t ∘ v) := by
    apply continuous_pi; intro i
    change Continuous (fun t : Time => coord.symm (F t *ᵥ coord (v i))+t.val • E 0)
    apply Continuous.add _ (continuous_subtype_val.smul continuous_const)
    apply coord.symm.continuous.comp
    exact cf.matrix_mulVec continuous_const
  have motion := embedded_hexagon_path _ con knots
  rw [polygonMap_map,polygonMap_map,Set.range_comp,Set.range_comp,funext first,funext last] at motion
  exact ⟨m,motion.symm⟩

end
end Tame.AffineHexagon
namespace Tame
open Set
noncomputable section

theorem AmbientIsotopic.conjugate {S T : Set Space} (h : AmbientIsotopic S T)
    (e : Space ≃ₜ Space) : AmbientIsotopic (e '' S) (e '' T) := by
  obtain ⟨H, cf, ci, start, stop⟩ := h
  let J (t : Time) := (e.symm.trans (H t)).trans e
  refine ⟨J, e.continuous.comp (cf.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))),
    e.continuous.comp (ci.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))), ?_, ?_⟩
  · intro x
    change e (H _ (e.symm x)) = x
    rw [start, e.apply_symm_apply]
  · rw [← stop, image_image, image_image]
    apply image_congr
    intro x _
    change e (H _ (e.symm (e x))) = e (H _ x)
    rw [e.symm_apply_apply]

theorem polygonMap_affine (E : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    polygonMap (E ∘ v) = E ∘ polygonMap v :=
  AffineHexagon.polygonMap_map E.toAffineMap v

theorem affine_trefoil_polygon (E : Space ≃ᵃ[ℝ] Space) {v : Fin 6 → Space}
    (embedded : Function.Injective (polygonMap v)) {m : Bool}
    (type : AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)) :
    ∃ n, AmbientIsotopic (range (polygonMap (E ∘ v))) (torusTrefoil n) := by
  obtain ⟨n, imageType⟩ := AffineHexagon.affine_image_type E v embedded
  have reflected := type.conjugate (AffineHexagon.mirrorHomeomorph n)
  change AmbientIsotopic (AffineHexagon.mirrorPoint n '' range (polygonMap v))
    (AffineHexagon.mirrorPoint n '' torusTrefoil m) at reflected
  rw [AffineHexagon.mirror_torus] at reflected
  refine ⟨xor n m, ?_⟩
  rw [polygonMap_affine,range_comp]
  exact imageType.trans reflected

theorem TrefoilHexagon.affine {v : Fin 6 → Space} (h : TrefoilHexagon v)
    (E : Space ≃ᵃ[ℝ] Space) : TrefoilHexagon (E ∘ v) := by
  obtain ⟨emb,m,iso⟩ := h
  refine ⟨?_,affine_trefoil_polygon E emb iso⟩
  rw [polygonMap_affine]
  exact E.injective.comp emb
end
end Tame
end

/-! ## Tame.Realization -/
section
/-!
# Realizing signed planar lifts by points of the unchanged knot

This is the approximation argument from Sections 3 and 9. All limits
below are pointwise at the six fixed parameters. The target is the
ambient-isotopy statement for the original curve, with either chirality.
-/
namespace Tame.Realization
open Set Filter Topology
noncomputable section

/-- Adding an affine height in direction n is reversible exactly when the
resulting slope in that direction is nonzero. -/
def affineHeight (F : Space →ᵃ[ℝ] ℝ) (n : Space) : Space →ᵃ[ℝ] Space :=
  AffineMap.id ℝ _ + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n).toAffineMap.comp F

theorem height_bij {F : Space →ᵃ[ℝ] ℝ} {n : Space} (h : 1 + F.linear n ≠ 0) :
    Function.Bijective (affineHeight F n) := by
  apply (affineHeight F n).linear_bijective_iff.mp
  suffices k : Function.Injective (affineHeight F n).linear from ⟨k,LinearMap.injective_iff_surjective.mp k⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x e
  change x + (F.linear x) • n = 0 at e
  have a := congrArg F.linear e
  rw [map_add,map_smul,smul_eq_mul,map_zero] at a
  have z : F.linear x = 0 := (mul_eq_zero.mp (show F.linear x * (1 + F.linear n) = 0 by
    rw [mul_add,mul_one]; exact a)).resolve_right h
  simpa [z] using e

/-- Rescale the coordinate normal to H = a, leaving the plane fixed. -/
def scale (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (r : ℝ) : Space →ᵃ[ℝ] Space :=
  affineHeight ((r-1) • (H.toAffineMap - AffineMap.const ℝ Space a)) n

def dilation (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (r : ℝ) (hr : r ≠ 0) : Space ≃ᵃ[ℝ] Space :=
  AffineEquiv.ofBijective (φ := scale H a n r) (height_bij (by
    change 1 + (r-1) * (H n - 0) ≠ 0
    simpa [hn] using hr))

/-- Even if there are infinitely many zeros, every sufficiently small
multiple of an admitted height occurs in this parameter neighborhood. -/
theorem realize_one {g : ℝ → ℝ} (cg : Continuous g) {t z : ℝ} (gt : g t = 0)
    (sign : z ≠ 0 → ∃ᶠ s in 𝓝 t, 0 < g s * z)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s, dist s t < ε ∧ g s = r * z := by
  by_cases hz : z = 0
  · exact Eventually.of_forall fun r => ⟨t, by simpa, by simp [gt,hz]⟩
  obtain ⟨s, hs, hball⟩ := ((sign hz).and_eventually
    (Metric.ball_mem_nhds t he)).exists
  have c : Continuous (fun x => g x * z) := cg.mul continuous_const
  have l : ∀ᶠ r in 𝓝 (0 : ℝ), r * z * z < g s * z :=
    (show Continuous (fun r : ℝ => r*z*z) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hs)
  filter_upwards [l.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr'
  have hr0 : 0 < r := hr'
  have lo : g t * z ≤ r * z * z := by
    rw [gt,zero_mul,mul_assoc]
    exact mul_nonneg hr0.le (mul_self_nonneg z)
  obtain ⟨x,hx,e⟩ := (convex_ball t ε).isPreconnected.intermediate_value
      (Metric.mem_ball_self he) hball c.continuousOn (show r*z*z ∈ Icc _ _ from ⟨lo,hr.le⟩)
  exact ⟨x,hx,mul_right_cancel₀ hz e⟩

/-- Choose the same scale for all contacts while preserving any open
condition at the original times. This is used for both five and six points. -/
theorem realize_near {n : ℕ} {g : ℝ → ℝ} {t z : Fin n → ℝ} {P : (Fin n → ℝ) → Prop}
    (cg : Continuous g) (gt : ∀ i, g (t i) = 0)
    (signs : ∀ i, z i ≠ 0 → ∃ᶠ s in 𝓝 (t i), 0 < g s * z i)
    (good : ∀ᶠ u in 𝓝 t, P u) :
    ∃ r : ℝ, 0 < r ∧ ∃ u, P u ∧ ∀ i, g (u i) = r * z i := by
  obtain ⟨ε,he,within⟩ := Metric.eventually_nhds_iff.mp good
  have joint : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∃ s, dist s (t i) < ε ∧ g s = r * z i :=
    eventually_all.mpr fun i => realize_one cg (gt i) (signs i) he
  obtain ⟨r,hr,hr'⟩ := (joint.and self_mem_nhdsWithin).exists
  have pos : 0 < r := hr'
  choose u close heights using hr
  exact ⟨r,pos,u,within ((dist_pi_lt_iff he).mpr close),heights⟩

theorem stable_times {t : Fin 6 → ℝ} (ord : StrictMono t) (span : t 5 < t 0 + 1) :
    ∀ᶠ u in 𝓝 t, StrictMono u ∧ u 5 < u 0 + 1 := by
  have all : ∀ᶠ u in 𝓝 t, ∀ i j : Fin 6, i < j → u i < u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt (ord hij)).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hij h).elim
  exact (all.and ((continuous_apply 5).continuousAt.eventually_lt
    ((continuous_apply 0).add continuous_const).continuousAt span)).mono
      fun _ h => ⟨fun i j => h.1 i j,h.2⟩

theorem realize_lift (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t) (span : t 5 < t 0 + 1)
    (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (plane : ∀ i, H (K.curve (t i)) = a) (z : Fin 6 → ℝ)
    (signs : ∀ i, z i ≠ 0 → ∃ᶠ s in 𝓝 (t i), 0 < (H (K.curve s) - a) * z i)
    (lift : Minor.Certified (fun i => K.curve (t i) + z i • n)) :
    Minor.HasCertificate K := by
  let g := fun s => H (K.curve s) - a
  have cg : Continuous g := (H.continuous_of_finiteDimensional.comp K.continuous).sub
      continuous_const
  have gt (i) : g (t i) = 0 := sub_eq_zero.mpr (plane i)
  let v := fun u : Fin 6 → ℝ => fun i => K.curve (u i) + (z i - g (u i)) • n
  have cv : Continuous v := continuous_pi fun i =>
    (K.continuous.comp (continuous_apply i)).add
      ((continuous_const.sub (cg.comp (continuous_apply i))).smul continuous_const)
  have base : Minor.Certified (v t) := by simpa only [v,gt,sub_zero] using lift
  have good : ∀ᶠ u in 𝓝 t, (StrictMono u ∧ u 5 < u 0 + 1) ∧ Minor.Certified (v u) :=
    (stable_times ord span).and (cv.continuousAt.eventually base.stable)
  obtain ⟨r,pos,u,⟨⟨increasing,width⟩,knot⟩,heights⟩ := realize_near cg gt signs good
  let E := dilation H a n hn r pos.ne'
  have eq : E ∘ (v u) = K.curve ∘ u := by
    funext i
    change (K.curve (u i) + (z i - g (u i)) • n) +
      ((r-1) * (H (K.curve (u i) + (z i - g (u i)) • n) - a)) • n = K.curve (u i)
    rw [map_add, map_smul, hn, smul_eq_mul, mul_one, add_assoc, ← add_smul]
    have h : H (K.curve (u i)) - a = r * z i := heights i
    rw [heights, show H (K.curve (u i)) = r * z i + a by linarith]
    module
  have original := knot.affine E
  rw [eq] at original
  exact Minor.of_cyclic K u increasing width original

end
end Tame.Realization
end

/-! ## Tame.Assembly -/
section

/-!
# From three signed columns to an inscribed trefoil

The input trefoil here is the *model*, prior to projection, and may be
independent of the knot. The planar knot points themselves do not have to
form an embedded polygon. Only the three signs used in the dependence
must occur arbitrarily close to their designated parameters.
-/
namespace Tame.Lift
open Model Filter Topology
noncomputable section

theorem Transverse.inPlane {P : Fin 6 → Space} {n : Space} {i j k : Fin 6}
    (span : Transverse P n i j k) {H : Space →ₗ[ℝ] ℝ} (hn : H n = 1)
    {a : ℝ} (hp : ∀ r, H (P r) = a) (l : Fin 6) : InPlane P i j k l := by
  unfold Transverse at span
  rw [Set.pair_comm (P k - P i) n, Set.insert_comm (P j - P i) n] at span
  have mem : P l - P i ∈ Submodule.span ℝ {n, P j - P i, P k - P i} := by
    rw [span]; exact Submodule.mem_top
  obtain ⟨c,z,hz,eq⟩ := Submodule.mem_span_insert.mp mem
  have hz' : H z = 0 := by
    obtain ⟨b,d,eq'⟩ := Submodule.mem_span_pair.mp hz
    rw [← eq']; simp [hp]
  have hc := congrArg H eq
  simp [hp,hn,hz'] at hc
  unfold InPlane
  rw [eq, ← hc, zero_smul, zero_add]
  exact hz

/-- Plane data for an affine projection of the model onto six points of K.
All labels except the traversal parameters t are in column order. -/
structure Record (K : Knot) (p : ℝ) (v w : Point) where
  t : Fin 6 → ℝ
  ord : StrictMono t
  width : t 5 < t 0 + 1
  P : Fin 6 → Space
  at_time : ∀ r, P (cyclicIndex r) = K.curve (t r)
  f : Space →ᵃ[ℝ] Space
  projection : ∀ r, f (modelSpaceVertex p v w r) = P r
  H : Space →ₗ[ℝ] ℝ
  a : ℝ
  n : Space
  unit : H n = 1
  plane : ∀ r, H (P r) = a

namespace Record
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

def Occurs (r : Fin 6) (s : ℝ) : Prop :=
  ∃ᶠ x in 𝓝 (R.t r), 0 < (R.H (K.curve x) - R.a) * s

theorem realize {h : Fin 6 → ℝ} (model : ModelCertificate p v w)
    (hb : b ≠ 0) (hd : d ≠ 0) (ker : kernel (changed p b d v w) h)
    (signs : ∀ r, h (cyclicIndex r) ≠ 0 → R.Occurs r (h (cyclicIndex r)))
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse R.P R.n i j k) : Minor.HasCertificate K := by
  obtain ⟨e,he⟩ := of_kernel hb hd ker R.f R.n R.projection hi hj hk hl span
    (span.inPlane R.unit R.plane l)
  apply Realization.realize_lift K R.t R.ord R.width R.H R.a R.n R.unit
    (fun r => by rw [← R.at_time]; exact R.plane _) (h ∘ cyclicIndex) signs
  unfold ModelCertificate at model
  simpa only [Function.comp_def,he,R.at_time] using model.affine e

/-- A signed dependence supported on three contacts, with a noncollinear
complement, suffices. No isolation assumption on any contact is needed. -/
theorem of_dependence (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    {sg : Fin 6 → ℝ} {u y z : Fin 6}
    (D : Dependence (changed p b d v w) sg u y z)
    (signs : ∀ r, cyclicIndex r ∈ ({u,y,z} : Set (Fin 6)) → R.Occurs r (sg (cyclicIndex r)))
    {i j k : Fin 6} (fixed : ∀ x ∈ ({i,j,k} : Set (Fin 6)), x ∉ ({u,y,z} : Set (Fin 6)))
    (span : Transverse R.P R.n i j k) : Minor.HasCertificate K := by
  have zero (x : Fin 6) (hx : x ∉ ({u,y,z} : Set (Fin 6))) : D.height x = 0 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx
    exact D.support x hx.1 hx.2.1 hx.2.2
  refine R.realize model hb hd D.kernel ?_ (zero i (fixed i (by simp)))
    (zero j (fixed j (by simp))) (zero k (fixed k (by simp))) D.ne_u span
  intro r h
  obtain ⟨c,hc,e⟩ := D.same_sign _ h
  apply (signs r (by by_contra hf; exact h (zero _ hf))).mono
  intro s hs
  rw [e,mul_left_comm]
  exact mul_pos hc hs
end Record
end
end Tame.Lift
end

/-! ## Tame.Exchange -/
section

/-! # Exchange of signed columns in Section 3 -/
namespace Tame.Lift
open Model
noncomputable section

def area (a b : ℝ × ℝ) := a.1 * b.2 - a.2 * b.1

theorem area_scaled (a b : ℝ × ℝ) (r s : ℝ) :
    area (r • a) (s • b) = r * s * area a b := by
  simp [area]
  ring

end
end Tame.Lift

namespace Tame.Model

theorem Ordered.area_ne {f : Fin 6 → ℝ × ℝ} (sec : Ordered f)
    {i j : Fin 6} (ne : i ≠ j) : Lift.area (f i) (f j) ≠ 0 := by
  unfold Lift.area
  rcases ne.lt_or_gt with lt|gt
  · rw [mul_comm (f i).2]
    exact (sec i j lt).ne'
  · rw [mul_comm (f i).2]
    exact (sub_neg.mpr (sub_pos.mp (sec j i gt))).ne

end Tame.Model

namespace Tame.Lift
open Model
noncomputable section

private theorem pos_or_exchange (U V W L : ℝ × ℝ)
    (e : U + V + W = 0) (uv : area U V ≠ 0)
    (ul : area U L ≠ 0) (vl : area V L ≠ 0) (wl : area W L ≠ 0) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • U + b • V + L = 0) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • V + b • W + L = 0) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • W + b • U + L = 0) := by
  let r := area V L / area U V
  let s := -area U L / area U V
  have eq : r • U + s • V + L = 0 := by
    apply eq_neg_iff_add_eq_zero.mp
    have c := Displacement.cramer_solve (-L) (u := U) (w := V) uv
    have a : Displacement.det (-L) V = area V L := by
      simp [Displacement.det,area,sub_eq_add_neg,add_comm,mul_comm]
    have b : Displacement.det U (-L) = -area U L := by
      simp [Displacement.det,area,sub_eq_add_neg,add_comm,mul_comm]
    rw [a,b] at c
    exact c
  have nr : r ≠ 0 := div_ne_zero vl uv
  have ns : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr ul) uv
  have ew : W = -(U + V) := by exact eq_neg_of_add_eq_zero_left (by rw [add_comm, e])
  have nrs : r ≠ s := by
    intro he
    apply wl
    rw [ew]
    have eL : L = r • (-(U + V)) := by
      rw [← he] at eq
      rw [smul_neg,smul_add]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm,eq])
    rw [eL]
    simp [area]
    ring
  by_cases both : 0 < r ∧ 0 < s
  · exact Or.inl ⟨r,s,both.1,both.2,eq⟩
  rcases nrs.lt_or_gt with lt|gt
  · have neg : r < 0 := lt_of_le_of_ne (not_lt.mp fun h => both ⟨h, h.trans lt⟩) nr
    right; left
    refine ⟨s-r,-r,sub_pos.mpr lt,neg_pos.mpr neg,?_⟩
    rw [ew]
    calc
      _ = r • U + s • V + L := by module
      _ = 0 := eq
  · have neg : s < 0 := lt_of_le_of_ne (not_lt.mp fun h => both ⟨h.trans gt, h⟩) ns
    right; right
    refine ⟨-s,r-s,neg_pos.mpr neg,sub_pos.mpr gt,?_⟩
    rw [ew]
    calc
      _ = r • U + s • V + L := by module
      _ = 0 := eq

private theorem signed_area_ne {f : Fin 6 → ℝ × ℝ} (sec : Sectors f)
    {i j : Fin 6} (ne : i ≠ j) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    area (r • (orient i • f i)) (s • (orient j • f j)) ≠ 0 := by
  rw [area_scaled, area_scaled]
  exact mul_ne_zero (mul_ne_zero hr hs)
    (mul_ne_zero (mul_ne_zero (orient_ne _) (orient_ne _)) (sec.ordered.area_ne ne))

private theorem reweight {f : Fin 6 → ℝ × ℝ} {sg : Fin 6 → ℝ}
    {u v l : Fin 6} (uv : u ≠ v) (ul : u ≠ l) (vl : v ≠ l)
    (su : sg u ≠ 0) (sv : sg v ≠ 0) (sl : sg l ≠ 0)
    {a b r s : ℝ} (pa : 0 < a) (pb : 0 < b) (pr : 0 < r) (ps : 0 < s)
    (e : r • ((a * sg u) • (orient u • f u)) + s • ((b * sg v) • (orient v • f v)) +
      sg l • (orient l • f l) = 0) :
    Nonempty (Dependence f sg u v l) := by
  refine ⟨⟨uv,ul,vl,r*a,s*b,1,mul_pos pr pa,mul_pos ps pb,one_pos,su,sv,sl,?_⟩⟩
  simpa only [smul_smul, mul_assoc, one_mul] using e

/-- A fourth signed column can replace one of the original three.
The index order in each new triple is chosen to preserve cyclic order within
the original triple. -/
theorem Dependence.exchange {f : Fin 6 → ℝ × ℝ} {sg : Fin 6 → ℝ} {u v w : Fin 6}
    (d : Dependence f sg u v w) (sec : Sectors f)
    {l : Fin 6} (ul : u ≠ l) (vl : v ≠ l) (wl : w ≠ l) (sl : sg l ≠ 0) :
    Nonempty (Dependence f sg u v l) ∨ Nonempty (Dependence f sg v w l) ∨
    Nonempty (Dependence f sg w u l) := by
  have nu := mul_ne_zero d.pa.ne' d.su
  have nv := mul_ne_zero d.pb.ne' d.sv
  have nw := mul_ne_zero d.pc.ne' d.sw
  rcases pos_or_exchange _ _ _ _ d.relation (signed_area_ne sec d.uv nu nv)
      (signed_area_ne sec ul nu sl) (signed_area_ne sec vl nv sl) (signed_area_ne sec wl nw sl)
      with ⟨_,_,pr,ps,e⟩ | ⟨_,_,pr,ps,e⟩ | ⟨_,_,pr,ps,e⟩
  · exact .inl (reweight d.uv ul vl d.su d.sv sl d.pa d.pb pr ps e)
  · exact .inr (.inl (reweight d.vw vl wl d.sv d.sw sl d.pb d.pc pr ps e))
  · exact .inr (.inr (reweight d.uw.symm wl ul d.sw d.su sl d.pc d.pa pr ps e))

theorem area_dependency (U V W : ℝ × ℝ) :
    area V W • U + area W U • V + area U V • W = 0 := by
  ext <;> simp [area] <;> ring

/-- A signed dependence on any ordered triple, with arbitrary
prescribed values on the three remaining labels. -/
theorem choose_signs {f : Fin 6 → ℝ × ℝ} (sec : Ordered f)
    {u v w : Fin 6} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (other : Fin 6 → ℝ) :
    ∃ sg : Fin 6 → ℝ, (∀ i, i ≠ u → i ≠ v → i ≠ w → sg i = other i) ∧
      Nonempty (Dependence f sg u v w) := by
  let sg : Fin 6 → ℝ := fun i =>
    if i = u then area (f v) (f w) * orient u
    else if i = v then area (f w) (f u) * orient v
    else if i = w then area (f u) (f v) * orient w
    else other i
  have su : sg u = area (f v) (f w) * orient u := by simp [sg]
  have sv : sg v = area (f w) (f u) * orient v := by simp [sg,uv.symm]
  have sw : sg w = area (f u) (f v) * orient w := by simp [sg,uw.symm,vw.symm]
  refine ⟨sg,fun i hu hv hw => by simp [sg, hu, hv, hw],
    ⟨⟨uv,uw,vw,1,1,1,one_pos,one_pos,one_pos,?_,?_,?_,?_⟩⟩⟩
  · rw [su]
    exact mul_ne_zero (sec.area_ne vw) (orient_ne u)
  · rw [sv]
    exact mul_ne_zero (sec.area_ne uw.symm) (orient_ne v)
  · rw [sw]
    exact mul_ne_zero (sec.area_ne uv) (orient_ne w)
  · have sq (i : Fin 6) : orient i * orient i = 1 := by unfold orient; split <;> norm_num
    simpa only [su, sv, sw, one_mul, smul_smul, mul_assoc, sq, mul_one]
      using area_dependency (f u) (f v) (f w)

end
end Tame.Lift
end

/-! ## Intrexagon.Balance -/
section

/-!
# A continuous scalar equation

Two nonnegative costs vary monotonically in opposite directions.
The exponential factor gives a unique balance point, including the case
where the two costs vanish there.
-/
namespace Tame.Vertical
open Filter Topology Set
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- A unique crossing of a monotone family moves continuously.
Test the equation at any two fixed parameters bracketing the crossing. -/
theorem continuous_crossing {g : X → ℝ} {F : X → ℝ → ℝ}
    (c : Continuous F.uncurry) (cg : Continuous g) (mono : ∀ x, Monotone (F x))
    (bounds : ∀ x, ∃ a b, F x a ≤ g x ∧ g x ≤ F x b)
    (single : ∀ x s t, F x s = g x → F x t = g x → s < t → False) :
    ∃ r : X → ℝ, Continuous r ∧ ∀ x t, F x t = g x ↔ t = r x := by
  have hit (x) : ∃ t, F x t = g x := by
    obtain ⟨a,b,lo,hi⟩ := bounds x
    exact intermediate_value_univ a b (c.uncurry_left x) (show g x ∈ Icc _ _ from ⟨lo,hi⟩)
  choose r hr using hit
  have eq (x t) : F x t = g x ↔ t = r x := by
    refine ⟨fun h => ?_,by rintro rfl; exact hr x⟩
    exact le_antisymm (le_of_not_gt (single x _ _ (hr x) h)) (le_of_not_gt (single x _ _ h (hr x)))
  have z (x) := (eq x (r x)).mpr rfl
  refine ⟨r,continuous_iff_continuousAt.mpr ?_,eq⟩
  intro x
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro s lt
    have neg : F x s < g x := lt_of_le_of_ne ((mono x lt.le).trans_eq (z x))
      (fun e => lt.ne ((eq x s).mp e))
    filter_upwards [(c.comp (Continuous.prodMk_left s)).continuousAt.eventually_lt cg.continuousAt neg] with y hy
    exact lt_of_not_ge fun le => hy.not_ge ((z y).symm.trans_le (mono y le))
  · intro s gt
    have pos : g x < F x s := lt_of_le_of_ne ((z x).symm.trans_le (mono x gt.le))
      (fun e => gt.ne ((eq x s).mp e.symm).symm)
    filter_upwards [cg.continuousAt.eventually_lt (c.comp (Continuous.prodMk_left s)).continuousAt pos] with y hy
    exact lt_of_not_ge fun le => hy.not_ge ((mono y le).trans_eq (z y))

def Balance (a b : X → ℝ → ℝ) (x : X) (r : ℝ) : Prop :=
  Real.exp r * a x r = b x r

structure Prices (a b : X → ℝ → ℝ) : Prop where
  ca : Continuous a.uncurry
  cb : Continuous b.uncurry
  pa : ∀ x r, 0 ≤ a x r
  pb : ∀ x r, 0 ≤ b x r
  inc : ∀ x, Monotone (a x)
  dec : ∀ x, Antitone (b x)
  distinct : ∀ x r s, r < s → a x s = 0 → b x r = 0 → False
  high : ∀ x R, ∃ s, 0 ≤ s ∧ R ≤ a x s
  low : ∀ x R, ∃ r, r ≤ 0 ∧ R ≤ b x r

namespace Prices
variable {a b : X → ℝ → ℝ}

private theorem unique (h : Prices a b) (x : X) {r s : ℝ}
    (br : Balance a b x r) (bs : Balance a b x s) (rs : r < s) : False := by
  by_cases z : a x s = 0
  · apply h.distinct x r s rs z
    have ar : a x r = 0 := le_antisymm ((h.inc x rs.le).trans_eq z) (h.pa _ _)
    rw [← br,ar,mul_zero]
  have lt := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr rs) (lt_of_le_of_ne (h.pa x s) (Ne.symm z))
  have absurd := ((mul_le_mul_of_nonneg_left (h.inc x rs.le) (Real.exp_pos r).le).trans_lt lt)
  rw [br,bs] at absurd
  exact absurd.not_ge (h.dec x rs.le)

/-- The solution is continuous in all parameters. -/
theorem solve (h : Prices a b) :
    ∃ r : X → ℝ, Continuous r ∧ ∀ x s, Balance a b x s ↔ s = r x := by
  let F (x : X) (s : ℝ) := Real.exp s * a x s - b x s
  have c : Continuous F.uncurry := ((Real.continuous_exp.comp continuous_snd).mul h.ca).sub h.cb
  have mono (x : X) : Monotone (F x) := fun s t st =>
    sub_le_sub (mul_le_mul (Real.exp_le_exp.mpr st) (h.inc x st) (h.pa _ _) (Real.exp_pos _).le)
      (h.dec x st)
  have bounds (x) : ∃ r s, F x r ≤ 0 ∧ 0 ≤ F x s := by
    obtain ⟨r,hr,lo⟩ := h.low x (a x 0)
    obtain ⟨s,hs,hi⟩ := h.high x (b x 0)
    have left : F x r ≤ 0 := sub_nonpos.mpr <|
      (mul_le_of_le_one_left (h.pa _ _) (Real.exp_le_one_iff.mpr hr)).trans
        ((h.inc x hr).trans lo)
    have right : 0 ≤ F x s := sub_nonneg.mpr <|
      (h.dec x hs).trans (hi.trans (le_mul_of_one_le_left (h.pa _ _) (Real.one_le_exp hs)))
    exact ⟨r,s,left,right⟩
  obtain ⟨r,cr,e⟩ := continuous_crossing c continuous_const mono bounds
    (fun x s t a b => h.unique x (sub_eq_zero.mp a) (sub_eq_zero.mp b))
  exact ⟨r,cr,fun x s => sub_eq_zero.symm.trans (e x s)⟩

end Prices
end
end Tame.Vertical
end

/-! ## Tame.Ray -/
section

/-!
Distance integrals in §§1–2 of *Inscribed trefoils on tame knots*.

The parameter space of bases is arbitrary. For example it can be a closed
annulus times a box. The unperturbed ray is represented by a family of
unit-speed lines S; its nonnegative stations are used for the geometry.
All integrals are computed before perturbing the rays. No assertions here
about how often a ray hits the knot are needed.
-/

noncomputable section
open Set Filter Metric

namespace Tame.Ray

variable {X Z : Type*} [MetricSpace X]

/-- Primitive of a continuous nonnegative function, including its orientation. -/
def primitive (d : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, d s

theorem primitive_sub {d : ℝ → ℝ} (hd : Continuous d) (a b : ℝ) :
    primitive d b - primitive d a = ∫ s in a..b, d s :=
  sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (hd.intervalIntegrable 0 a) (hd.intervalIntegrable a b)).symm

theorem primitive_mono {d : ℝ → ℝ} (hd : Continuous d) (hn : ∀ s, 0 ≤ d s) :
    Monotone (primitive d) := by
  intro a b hab
  rw [← sub_nonneg, primitive_sub hd]
  exact intervalIntegral.integral_nonneg_of_forall hab hn

/-- If the primitive is constant across a nondegenerate interval, its
integrand vanishes *everywhere* there, including at the endpoints. -/
theorem primitive_eq_iff {d : ℝ → ℝ} (hd : Continuous d) (hn : ∀ s, 0 ≤ d s)
    {a b : ℝ} (hab : a < b) :
    primitive d a = primitive d b ↔ ∀ s ∈ Icc a b, d s = 0 := by
  have diff := primitive_sub hd a b
  constructor
  · intro he s hs
    by_contra hs'
    have hp := (hn s).lt_of_ne (Ne.symm hs')
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (f := fun _ => (0 : ℝ)) continuousOn_const hd.continuousOn
      (fun t _ => hn t) ⟨s, hs, hp⟩
    rw [intervalIntegral.integral_zero,← diff,he,sub_self] at hi
    exact (lt_irrefl _ hi)
  · intro h
    have hi : (∫ t in a..b, d t) = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hab.le]
        exact h)
    rw [intervalIntegral.integral_zero,← diff] at hi
    exact (sub_eq_zero.mp hi).symm

private theorem integral_linear (b : ℝ) : (∫ s in (0 : ℝ)..b, s) = b ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) (fun x : ℝ => x) b
  rw [sub_self,sub_zero,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by
    rw [mul_two,sq]
    exact (sub_eq_iff_eq_add.mp h).symm)

/-- G in the paper. The integrand is distance to the whole compact knot. -/
def progress (K : Set X) (S : Z → ℝ → X) (z : Z) (t : ℝ) : ℝ :=
  primitive (fun s => infDist (S z s) K) t

variable {K : Set X} {S : Z → ℝ → X} {z : Z}

@[simp] theorem progress_zero : progress K S z 0 = 0 := by
  simp [progress, primitive]

theorem continuous_progress [TopologicalSpace Z] (hS : Continuous S.uncurry) :
    Continuous (progress K S).uncurry :=
  intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun z s => infDist (S z s) K) ((continuous_infDist_pt K).comp hS)

theorem progress_mono (hs : Isometry (S z)) :
    Monotone (progress K S z) :=
  primitive_mono ((continuous_infDist_pt K).comp hs.continuous)
    (fun _ => infDist_nonneg)

theorem progress_upper (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) : progress K S z t ≤ t ^ 2 / 2 := by
  have hd := (continuous_infDist_pt K).comp hs.continuous
  calc
    progress K S z t ≤ (∫ r in (0 : ℝ)..t, r) := by
      apply intervalIntegral.integral_mono_on ht (hd.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _)
      intro r hr
      have hi := infDist_le_dist_of_mem (x := S z r) h0
      rw [hs.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hi
      exact hi
    _ = t ^ 2 / 2 := integral_linear t

/-- A single excursion, anywhere in the prefix, incurs a quadratic cost. -/
theorem progress_lower (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t r u : ℝ} (hr : r ∈ Icc 0 t) (hu : 0 ≤ u) (hit : u ≤ infDist (S z r) K) :
    u ^ 2 / 2 ≤ progress K S z t := by
  have hd : Continuous (fun s => infDist (S z s) K) :=
    (continuous_infDist_pt K).comp hs.continuous
  have hru : u ≤ r := by
    have hi := hit.trans (infDist_le_dist_of_mem h0)
    rwa [hs.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hi
  have hcost : (∫ s in r-u..r, s - (r-u)) = u ^ 2 / 2 := by
    have eq := intervalIntegral.integral_comp_sub_right (a := r-u) (b := r)
      (fun x : ℝ => x) (r-u)
    rw [sub_self,sub_sub_cancel,integral_linear] at eq
    exact eq
  calc
    u ^ 2 / 2 = (∫ s in r-u..r, s - (r-u)) := hcost.symm
    _ ≤ ∫ s in r-u..r, infDist (S z s) K := by
      apply intervalIntegral.integral_mono_on (sub_le_self _ hu)
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)
        (hd.intervalIntegrable _ _)
      intro s hs'
      have hl := infDist_le_infDist_add_dist (s := K) (x := S z r) (y := S z s)
      rw [hs.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'.2)] at hl
      change s - (r - u) ≤ infDist (S z s) K
      linarith
    _ = progress K S z r - progress K S z (r-u) := (primitive_sub hd _ _).symm
    _ ≤ progress K S z r := sub_le_self _ (by
      simpa using progress_mono (K := K) hs (sub_nonneg.mpr hru))
    _ ≤ progress K S z t := progress_mono hs hr.2

/-- Before the integral exceeds the threshold the entire prefix stays
near the knot. Apply the same estimate at the far end to bracket the cutoff. -/
theorem prefix_near (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {ρ t r : ℝ} (hp : 0 < ρ) (hr : r ∈ Icc 0 t) (cost : progress K S z t ≤ ρ ^ 2) :
    infDist (S z r) K < 3 * ρ / 2 := by
  by_contra! ge
  have low := progress_lower hs h0 hr (by positivity : 0 ≤ 3 * ρ / 2) ge
  nlinarith only [low,cost,sq_pos_of_pos hp]

/-- Every counted station lies at least ρ along the ray. -/
theorem counted_ge (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t ρ : ℝ} (ht : 0 ≤ t) (hc : ρ ^ 2 / 2 ≤ progress K S z t) :
    ρ ≤ t := by
  have hh := hc.trans (progress_upper hs h0 ht)
  by_contra! h
  nlinarith

/-- The left side of the paper's equation for f, with M = diam K + 2. -/
def tilted (K : Set X) (S : Z → ℝ → X) (ρ : ℝ) (z : Z) (t : ℝ) : ℝ :=
  progress K S z t + ρ ^ 2 * t / (2 * (diam K + 2))

theorem tilted_strictMono (hs : Isometry (S z)) {ρ : ℝ} (hp : 0 < ρ) :
    StrictMono (tilted K S ρ z) := by
  have hden : 0 < 2 * (diam K + 2) := by linarith [diam_nonneg (s := K)]
  intro s t hst
  exact add_lt_add_of_le_of_lt (progress_mono hs hst.le)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst (sq_pos_of_pos hp)) hden)

/-- The cutoff is unique, continuous and usable simultaneously for all
perturbations within ρ/2. Beyond it the integral test holds, and up to it
the perturbed ray is inside the open 2ρ-neighborhood of the knot. -/
structure IsCutoff [TopologicalSpace Z] (K : Set X) (S : Z → ℝ → X) (ρ : ℝ)
    (f : Z → ℝ) : Prop where
  continuous : Continuous f
  bounds : ∀ z, f z ∈ Ioo 0 (diam K + 2)
  equation : ∀ z t, tilted K S ρ z t = ρ ^ 2 ↔ t = f z
  counted : ∀ z t, f z ≤ t → ρ ^ 2 / 2 ≤ progress K S z t
  tube : ∀ z t, t ∈ Icc 0 (f z) → ∀ x, dist x (S z t) ≤ ρ / 2 →
    ∃ y ∈ K, dist x y < 2 * ρ

theorem existsUnique_cutoff [TopologicalSpace Z] (hK : IsCompact K)
    (hS : Continuous S.uncurry) (hs : ∀ z, Isometry (S z)) (h0 : ∀ z, S z 0 ∈ K)
    {ρ : ℝ} (hp : 0 < ρ) (hsmall : ρ < 1 / 10) :
    ∃! f : Z → ℝ, IsCutoff K S ρ f := by
  have hM : 0 < diam K + 2 := by linarith [diam_nonneg (s := K)]
  have hden : 0 < 2 * (diam K + 2) := by linarith
  have hcont : Continuous (tilted K S ρ).uncurry :=
    (continuous_progress (K := K) hS).add
      ((continuous_const.mul continuous_snd).div_const _)
  have hlt (z : Z) : tilted K S ρ z 0 < ρ ^ 2 := by
    simpa [tilted] using sq_pos_of_pos hp
  have hgt (z : Z) : ρ ^ 2 < tilted K S ρ z (diam K + 2) := by
    by_contra! le
    have cost : progress K S z (diam K + 2) ≤ ρ ^ 2 :=
      (le_add_of_nonneg_right (div_pos (mul_pos (sq_pos_of_pos hp) hM) hden).le).trans le
    have near := prefix_near (hs z) (h0 z) hp ⟨hM.le,le_rfl⟩ cost
    have h := dist_le_infDist_add_diam (x := S z (diam K + 2)) hK.isBounded (h0 z)
    rw [(hs z).dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hM.le] at h
    linarith only [h,near,hsmall]
  have mono (z) := tilted_strictMono (K := K) (hs z) hp
  obtain ⟨f,cf,ef⟩ := Vertical.continuous_crossing hcont (continuous_const (y := ρ ^ 2))
    (fun z => (mono z).monotone) (fun z => ⟨_,_,(hlt z).le,(hgt z).le⟩)
    (fun z _ _ s t lt => (mono z lt).ne (s.trans t.symm))
  have bf (z) : f z ∈ Ioo 0 (diam K + 2) := by
    have e := (ef z (f z)).mpr rfl
    exact ⟨(mono z).lt_iff_lt.mp ((hlt z).trans_eq e.symm),
      (mono z).lt_iff_lt.mp (e.trans_lt (hgt z))⟩
  refine ⟨f, ⟨cf, bf, ef, ?_, ?_⟩, ?_⟩
  · intro z t ht
    apply le_trans _ (progress_mono (hs z) ht)
    have e := (ef z (f z)).mpr rfl
    unfold tilted at e
    have e' : ρ ^ 2 * f z / (2 * (diam K + 2)) ≤ ρ ^ 2 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left (bf z).2.le (sq_nonneg ρ)]
    linarith
  · intro z t ht x hx
    have e := (ef z (f z)).mpr rfl
    unfold tilted at e
    have ht0 := div_pos (mul_pos (sq_pos_of_pos hp) (bf z).1) hden
    have hnear := prefix_near (hs z) (h0 z) hp ht ((le_add_of_nonneg_right ht0.le).trans_eq e)
    apply (infDist_lt_iff ⟨_, h0 z⟩).mp
    have hi := infDist_le_infDist_add_dist (x := x) (y := S z t) (s := K)
    linarith
  · intro g hg
    ext z
    exact (ef z (g z)).mp ((hg.equation z (g z)).mpr rfl)

section StraightIntervals

/-- The unnormalized coordinate along the curve. -/
def lineMass (γ : ℝ → X) (L : Set X) : ℝ → ℝ :=
  primitive (fun s => infDist (γ s) L)

/-- A real lift of the paper's normalized coordinate on the period [0,1]. -/
def lineCoordinate (γ : ℝ → X) (L : Set X) (t : ℝ) : ℝ :=
  lineMass γ L t / lineMass γ L 1

variable {γ : ℝ → X} {L : Set X}

theorem lineMass_eq_iff (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    {a b : ℝ} (hab : a < b) :
    lineMass γ L a = lineMass γ L b ↔ ∀ s ∈ Icc a b, γ s ∈ L := by
  rw [lineMass, primitive_eq_iff (d := fun s => infDist (γ s) L) ((continuous_infDist_pt L).comp hγ)
    (fun _ => infDist_nonneg) hab]
  simp only [hc.mem_iff_infDist_zero hne]

theorem lineMass_mono (hγ : Continuous γ) : Monotone (lineMass γ L) :=
  primitive_mono ((continuous_infDist_pt L).comp hγ) (fun _ => infDist_nonneg)

@[simp] theorem lineMass_zero : lineMass γ L 0 = 0 := by simp [lineMass, primitive]

theorem lineMass_pos (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    (hoff : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ L) : 0 < lineMass γ L 1 := by
  have h := lineMass_mono (L := L) hγ zero_le_one
  have hn : lineMass γ L 0 ≠ lineMass γ L 1 := by
    obtain ⟨s, hs, hnot⟩ := hoff
    exact fun he => hnot ((lineMass_eq_iff hγ hc hne zero_lt_one).mp he s hs)
  simpa using h.lt_of_ne hn

theorem lineCoordinate_properties (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    (hoff : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ L) :
    lineCoordinate γ L 0 = 0 ∧ lineCoordinate γ L 1 = 1 ∧
    Monotone (lineCoordinate γ L) ∧
    ∀ a b, a < b →
      (lineCoordinate γ L a = lineCoordinate γ L b ↔ ∀ s ∈ Icc a b, γ s ∈ L) := by
  have hp := lineMass_pos hγ hc hne hoff
  refine ⟨by simp [lineCoordinate], div_self hp.ne', ?_, ?_⟩
  · intro a b hab
    exact div_le_div_of_nonneg_right (lineMass_mono hγ hab) hp.le
  · intro a b hab
    exact (div_left_inj₀ hp.ne').trans (lineMass_eq_iff hγ hc hne hab)

end StraightIntervals

section Hits
variable {X Z T : Type*} [MetricSpace X] [MetricSpace T] [CompactSpace T]
variable {S : Z → ℝ → X}

variable [TopologicalSpace Z] [CompactSpace Z] {u : Z × T → X}

/-- The set of hits of a given closed color relation after a moving cutoff. -/
def hitSet (C : Set (Z × T)) (u : Z × T → X) (R : Z → ℝ → X) (f : Z → ℝ)
    (M : ℝ) : Set (Z × ℝ) :=
  {p | p.2 ∈ Icc (f p.1) M ∧ ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)}

theorem compact_hits {C : Set (Z × T)} (hC : IsClosed C) (hu : Continuous u)
    {R : Z → ℝ → X} (hR : Continuous R.uncurry)
    {f : Z → ℝ} (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (M : ℝ) :
    IsCompact (hitSet C u R f M) := by
  have hroot : IsClosed {p : Z × ℝ | ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)} := by
    let D := {q : (Z × ℝ) × T | (q.1.1,q.2) ∈ C ∧ R q.1.1 q.1.2 = u (q.1.1,q.2)}
    have hD : IsClosed D :=
      (hC.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_eq (hR.comp continuous_fst) (hu.comp (continuous_fst.fst.prodMk continuous_snd)))
    have he : {p : Z × ℝ | ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)} = Prod.fst '' D := by
      ext p
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨(p,a),⟨ha,h⟩,rfl⟩
      · rintro ⟨⟨p,a⟩,h,rfl⟩
        exact ⟨a,h⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace D hD
  have hbound : IsClosed {p : Z × ℝ | p.2 ∈ Icc (f p.1) M} :=
    (isClosed_le (hf.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hh : IsClosed (hitSet C u R f M) := hbound.inter hroot
  apply (isCompact_univ.prod (isCompact_Icc (a := 0) (b := M))).of_isClosed_subset hh
  intro p hp
  exact ⟨mem_univ _, le_trans (h0 _) hp.1.1, hp.1.2⟩

end Hits

end Tame.Ray
end
end

/-! ## Tame.KnotRay -/
section

/-!
Secant rays of the parametrized knot of the main statement. We use the closed
parameter rectangle [0,1] × [τ,1−τ] and verify that the rays and their
cutoffs agree at the two edges identified in the annulus.
-/
noncomputable section
open Set Metric
namespace Tame.Ray

variable (K : Knot)

theorem knot_fract (x : ℝ) : K.curve (Int.fract x) = K.curve x := by
  simpa only [Int.fract, mul_one] using K.periodic.sub_int_mul_eq (x := x) ⌊x⌋

section
open Filter Topology Set
variable {K : Knot} {s t : ℝ}

theorem fract_of_curve_eq (e : K.curve s = K.curve t) : Int.fract s = Int.fract t :=
  K.embedded ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ((knot_fract K s).trans (e.trans (knot_fract K t).symm))

theorem period_of_curve_eq (e : K.curve s = K.curve t) : Function.Periodic K.curve (t-s) := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp (fract_of_curve_eq e.symm)
  rw [hz]
  simpa only [mul_one] using K.periodic.int_mul z

theorem transfer_often {R : Space → Prop} (eq : K.curve s = K.curve t)
    (h : ∃ᶠ u in 𝓝 s, R (K.curve u)) : ∃ᶠ u in 𝓝 t, R (K.curve u) := by
  have lim : Tendsto (fun u => u + (t-s)) (𝓝 s) (𝓝 t) := by
    simpa only [id_eq, add_sub_cancel] using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 s) (𝓝 s)).add_const (t-s)
  intro never
  obtain ⟨u,hu,no⟩ := (h.and_eventually (lim.eventually never)).exists
  exact no (show R (K.curve (u + (t-s))) by rwa [period_of_curve_eq eq])

end

theorem knot_distinct {a b : ℝ} (h : a < b) (h' : b < a + 1) : K.curve a ≠ K.curve b := by
  intro e
  obtain ⟨j,hj⟩ := Int.fract_eq_fract.mp (fract_of_curve_eq e.symm)
  have p : (0 : ℝ) < j := hj ▸ sub_pos.mpr h
  have q : (j : ℝ) < 1 := hj ▸ sub_lt_iff_lt_add'.mpr h'
  exact (show (1:ℤ) ≤ j from Int.add_one_le_of_lt (by exact_mod_cast p)).not_gt (by exact_mod_cast q)

/-- Two lifts less than one turn apart coincide. -/
theorem knot_eq_of_close {s t : ℝ} (e : K.curve s = K.curve t)
    (st : s < t + 1) (ts : t < s + 1) : s = t := by
  exact le_antisymm (le_of_not_gt fun h => knot_distinct K h st e.symm)
    (le_of_not_gt fun h => knot_distinct K h ts e)

theorem knot_compact : IsCompact (range K.curve) := by
  rw [← K.periodic.image_Icc zero_lt_one 0]
  exact isCompact_Icc.image K.continuous

/-- A whole turn presents every subset of the knot by its lifts. -/
theorem turn_image {C : Set Space} (sub : C ⊆ range K.curve) (a : ℝ) :
    K.curve '' (Icc a (a+1) ∩ K.curve ⁻¹' C) = C := by
  rw [image_inter_preimage, K.periodic.image_Icc zero_lt_one, inter_eq_right.mpr sub]

/-- Cutting away from a closed set of parameters gives an embedding. -/
theorem turn_embedding {S : Set ℝ} {a : ℝ} (cl : IsClosed S) (off : a ∉ S) :
    Topology.IsEmbedding (fun u : ↥(Icc a (a+1) ∩ S) => K.curve u) := by
  let D := Icc a (a+1) ∩ S
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_right cl)
  have gap (x y : D) : x.val < y.val + 1 :=
    x.property.1.2.trans_lt (add_lt_add_left
      (y.property.1.1.lt_of_ne fun e => off (e.symm ▸ y.property.2)) _)
  exact ((K.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun x y e => Subtype.ext (knot_eq_of_close K e (gap x y) (gap y x)))).isEmbedding

/-- First coordinate is the initial parameter; the second is the forward gap. -/
abbrev Base (τ : ℝ) := Time × Icc τ (1-τ)

variable {τ : ℝ}

def first (z : Base τ) : Space := K.curve z.1
def second (z : Base τ) : Space := K.curve (z.1.val + z.2.val)
def direction (z : Base τ) : Space :=
  ‖second K z - first K z‖⁻¹ • (second K z - first K z)

def secant (z : Base τ) (r : ℝ) : Space := second K z + r • direction K z

theorem secant_nonzero (hτ : 0 < τ) (z : Base τ) : second K z - first K z ≠ 0 :=
  sub_ne_zero.mpr (knot_distinct K
    (lt_add_of_pos_right _ (hτ.trans_le z.2.property.1))
    (add_lt_add_right (z.2.property.2.trans_lt (sub_lt_self _ hτ)) _)).symm

theorem secant_continuous (hτ : 0 < τ) : Continuous (secant K (τ := τ)).uncurry := by
  have hP : Continuous (first K (τ := τ)) := K.continuous.comp continuous_fst.subtype_val
  have hQ : Continuous (second K (τ := τ)) :=
    K.continuous.comp (continuous_fst.subtype_val.add continuous_snd.subtype_val)
  have hD : Continuous (direction K (τ := τ)) :=
    ((hQ.sub hP).norm.inv₀ fun z => norm_ne_zero_iff.mpr (secant_nonzero K hτ z)).smul
      (hQ.sub hP)
  exact (hQ.comp continuous_fst).add (continuous_snd.smul (hD.comp continuous_fst))

theorem Split.scalar_direction (K : Knot) {τ : ℝ} (ht : 0 < τ) (z : Base τ) :
    second K z - first K z = ‖second K z - first K z‖ • direction K z := by
  rw [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr (secant_nonzero K ht z))]

theorem Split.direction_norm (K : Knot) {τ : ℝ} (ht : 0 < τ) (z : Base τ) :
    ‖direction K z‖ = 1 := by
  rw [direction,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (secant_nonzero K ht z))]

theorem secant_isometry (hτ : 0 < τ) (z : Base τ) : Isometry (secant K z) := by
  have hd := Split.direction_norm K hτ z
  apply isometry_iff_dist_eq.mpr
  intro a b
  rw [dist_eq_norm, secant, secant, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul, hd, mul_one, Real.norm_eq_abs, Real.dist_eq]

@[simp] theorem secant_zero (z : Base τ) : secant K z 0 = second K z := by
  simp [secant]

theorem secant_first (hτ : 0 < τ) (z : Base τ) :
    secant K z (-‖second K z - first K z‖) = first K z := by
  rw [secant,neg_smul,← Split.scalar_direction K hτ z,← sub_eq_add_neg,sub_sub_cancel]

theorem secant_mem (z : Base τ) : secant K z 0 ∈ range K.curve := by
  rw [secant_zero]
  exact ⟨_, rfl⟩

def bottom (t : Icc τ (1 - τ)) : Base τ := (⟨0, ⟨le_rfl,zero_le_one⟩⟩,t)
def topEdge (t : Icc τ (1 - τ)) : Base τ := (⟨1, ⟨zero_le_one,le_rfl⟩⟩,t)

theorem first_periodic (t : Icc τ (1 - τ)) : first K (topEdge t) = first K (bottom t) := by
  simpa [first, topEdge, bottom] using K.periodic 0

theorem secant_periodic (t : Icc τ (1 - τ)) :
    secant K (topEdge t) = secant K (bottom t) := by
  have hQ : second K (topEdge t) = second K (bottom t) := by
    simpa [second, topEdge, bottom, add_comm] using K.periodic (t : ℝ)
  funext r
  rw [secant, secant, direction, direction, first_periodic, hQ]

/-- The continuous cutoff exists for the genuine secants of every continuous knot.
The equality of the identified edge values is part of the conclusion. -/
theorem knot_cutoff (hτ : 0 < τ) {ρ : ℝ} (hp : 0 < ρ) (hsmall : ρ < 1/10) :
    ∃ f : Base τ → ℝ,
      IsCutoff (range K.curve) (secant K) ρ f ∧
      (∀ t, f (topEdge t) = f (bottom t)) := by
  obtain ⟨f,hf,_⟩ := existsUnique_cutoff (knot_compact K) (secant_continuous K hτ)
    (secant_isometry K hτ) (secant_mem K) hp hsmall
  refine ⟨f,hf,fun t => (hf.equation (bottom t) _).mp ?_⟩
  have h := (hf.equation (topEdge t) _).mpr rfl
  unfold tilted progress at h ⊢
  rw [secant_periodic K t] at h
  exact h

/-- The offset from the initial parameter is represented on [0,1]. -/
def travel (p : Base τ × Time) : Space := K.curve (p.1.1.val + p.2.val)

theorem travel_continuous : Continuous (travel K (τ := τ)) :=
  K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_snd.subtype_val)

/-- Closed subarcs for the two colors. The trimming is uniform in the base. -/
def red (τ : ℝ) : Set (Base τ × Time) :=
  {p | 2*τ ≤ p.2.val ∧ p.2.val + 2*τ ≤ p.1.2.val}

def blue (τ : ℝ) : Set (Base τ × Time) :=
  {p | p.1.2.val + 2*τ ≤ p.2.val ∧ p.2.val + 2*τ ≤ 1}

theorem red_closed : IsClosed (red τ) :=
  (isClosed_le continuous_const continuous_snd.subtype_val).inter
    (isClosed_le (continuous_snd.subtype_val.add continuous_const) continuous_fst.snd.subtype_val)

theorem blue_closed : IsClosed (blue τ) :=
  (isClosed_le (continuous_fst.snd.subtype_val.add continuous_const)
    continuous_snd.subtype_val).inter
      (isClosed_le (continuous_snd.subtype_val.add continuous_const) continuous_const)

theorem splice_shift {K : Knot} {x y : ℝ} (e : K.curve x = K.curve y) (r : ℝ) :
    K.curve (x+r) = K.curve (y+r) := by
  simpa only [add_right_comm x r,add_sub_cancel] using (period_of_curve_eq e (x+r)).symm

def fieldKey (z : Base τ) (x : Space) := (first K z,z.2.val,x)

theorem colors_distinct (hτ : 0 < τ) (z : Base τ) (a b : Time)
    (ha : (z,a) ∈ red τ) (hb : (z,b) ∈ blue τ) :
    travel K (z,a) ≠ travel K (z,b) := by
  have pos := mul_pos (two_pos : (0:ℝ) < 2) hτ
  have lt : a.val < b.val := ((lt_add_of_pos_right _ pos).trans_le ha.2).trans
    ((lt_add_of_pos_right _ pos).trans_le hb.1)
  have bl : b.val < 1 := (lt_add_of_pos_right _ pos).trans_le hb.2
  exact knot_distinct K (add_lt_add_right lt _)
    ((add_lt_add_right bl _).trans_le (add_le_add_left (le_add_of_nonneg_right a.property.1) _))

/-- The four cyclic gaps are the distances from the initial point to the
red hit, from that hit to the second point, from there to the blue hit and
from that hit back to the initial point. -/
def Gaps (z : Base τ) (a b : Time) (σ : ℝ) : Prop :=
  σ ≤ a.val ∧ σ ≤ z.2.val - a.val ∧ σ ≤ b.val - z.2.val ∧ σ ≤ 1 - b.val

/-- Uniform clearance for a counted hit, regardless of the perturbation.
All three distances are measured in the lifted parameter interval. -/
structure Margins (ρ τ σ : ℝ) : Prop where
  tau_pos : 0 < τ
  tau_small : τ < 1/4
  sigma_pos : 0 < σ
  sigma_small : σ ≤ ρ/2
  trim : ∀ (z : Base τ) (a : Time) (r : ℝ),
    0 ≤ r → ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r →
    dist (travel K (z,a)) (secant K z r) ≤ σ →
    (a.val ≤ z.2.val → (z,a) ∈ red τ) ∧
    (z.2.val ≤ a.val → (z,a) ∈ blue τ)
  small : σ ≤ 2*τ
  selector : ∃ F : Space × ℝ × Space → ℝ, Continuous F ∧
    (∀ y, F y ∈ Icc (0 : ℝ) 1) ∧
    ∀ (z : Base τ) (a b : Time), (z,a) ∈ red τ → (z,b) ∈ blue τ →
    ∀ x : Space, (dist x (travel K (z,a)) ≤ 2*σ → F (fieldKey K z x) = 0) ∧
      (dist x (travel K (z,b)) ≤ 2*σ → F (fieldKey K z x) = 1)

/-- The same color separation that glues the fields keeps the stations apart. -/
theorem Margins.separate {K : Knot} {ρ τ σ : ℝ} (m : Margins K ρ τ σ)
    (z : Base τ) (a b : Time) (r s : ℝ) (ha : (z,a) ∈ red τ) (hb : (z,b) ∈ blue τ)
    (hra : dist (travel K (z,a)) (secant K z r) ≤ σ)
    (hsb : dist (travel K (z,b)) (secant K z s) ≤ σ) :
    Gaps z a b σ ∧ σ ≤ |r-s| := by
  refine ⟨⟨m.small.trans ha.1,m.small.trans (le_sub_iff_add_le'.mpr ha.2),
    m.small.trans (le_sub_iff_add_le'.mpr hb.1),m.small.trans (le_sub_iff_add_le'.mpr hb.2)⟩,?_⟩
  by_contra! lt
  obtain ⟨F,_,_,pick⟩ := m.selector
  obtain ⟨red0,blue1⟩ := pick z a b ha hb (secant K z r)
  rw [dist_comm] at hra hsb
  have tri := dist_triangle (secant K z r) (secant K z s) (travel K (z,b))
  rw [(secant_isometry K m.tau_pos z).dist_eq, Real.dist_eq] at tri
  rw [two_mul] at red0 blue1
  exact zero_ne_one ((red0 (hra.trans (le_add_of_nonneg_right m.sigma_pos.le))).symm.trans
    (blue1 (tri.trans (add_le_add lt.le hsb))))

theorem knot_margins {ρ : ℝ} (hp : 0 < ρ) : ∃ τ σ, Margins K ρ τ σ := by
  have c : Continuous (fun p : Time × Time => K.curve (p.1.val + p.2.val)) :=
    K.continuous.comp (continuous_fst.subtype_val.add continuous_snd.subtype_val)
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) (ρ/2) (half_pos hp)
  let τ := min (δ/3) (1/8)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ' : τ < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let g (p : Base τ × Time) := fieldKey K p.1 (travel K p)
  have cg : Continuous g :=
    (K.continuous.comp continuous_fst.fst.subtype_val).prodMk
      (continuous_fst.snd.subtype_val.prodMk (travel_continuous K))
  have dis : Disjoint (g '' red τ) (g '' blue τ) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨z,a⟩,ha,rfl⟩ ⟨⟨w,b⟩,hb,e⟩
    change (first K w,w.2.val,travel K (w,b)) = (first K z,z.2.val,travel K (z,a)) at e
    obtain ⟨eq,ee⟩ := Prod.mk.inj e
    obtain ⟨gap,et⟩ := Prod.mk.inj ee
    exact colors_distinct K hτ z a b ha
      ⟨by change z.2.val + 2*τ ≤ b.val; rw [← gap]; exact hb.1,hb.2⟩
      (et.symm.trans (splice_shift eq b.val))
  obtain ⟨η,hη,sep⟩ := dis.exists_cthickenings (red_closed.isCompact.image cg)
    (blue_closed.isCompact.image cg).isClosed
  let σ := min (2*τ) (min (ρ/2) (η/2))
  have hσ : 0 < σ := lt_min (by positivity) (lt_min (half_pos hp) (half_pos hη))
  have hσρ : σ ≤ ρ/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  refine ⟨τ,σ,hτ,hτ',hσ,hσρ,?_,min_le_left _ _,?_⟩
  · intro z a r hr hc hd
    have hiso := secant_isometry K hτ z
    have hg := counted_ge hiso (secant_mem K z) hr hc
    have away (u : Time) (s : ℝ) (hs : s ≤ 0)
        (he : secant K z s = K.curve (z.1.val + u.val)) : 2*τ < |a.val - u.val| := by
      by_contra! h
      have near : dist (z.1,a) (z.1,u) < δ := by
        rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Subtype.dist_eq,Real.dist_eq]
        linarith only [h,hδ,show τ ≤ δ/3 from min_le_left _ _]
      have hnear := hcont near
      change dist (travel K (z,a)) (K.curve (z.1.val + u.val)) < ρ/2 at hnear
      rw [← he] at hnear
      have far : ρ ≤ r - s := le_sub_iff_add_le.mpr ((add_le_of_nonpos_right hs).trans hg)
      have tri := dist_triangle (secant K z r) (travel K (z,a)) (secant K z s)
      rw [hiso.dist_eq,Real.dist_eq,abs_of_pos (hp.trans_le far),dist_comm (secant K z r)] at tri
      exact far.not_gt (tri.trans_lt ((add_lt_add_of_le_of_lt (hd.trans hσρ) hnear).trans_eq
        (add_halves ρ)))
    have hfirst := secant_first K hτ z
    have hp0 : 2*τ < |a.val-0| := away 0 _ (neg_nonpos.mpr (norm_nonneg _))
      (by change _ = K.curve (z.1.val+0); rw [add_zero]; exact hfirst)
    have hp1 : 2*τ < |a.val-1| := away 1 _ (neg_nonpos.mpr (norm_nonneg _))
      (by change _ = K.curve (z.1.val+1); rw [K.periodic]; exact hfirst)
    have hp2 : 2*τ < |a.val-z.2.val| := away
      ⟨z.2.val,hτ.le.trans z.2.property.1,z.2.property.2.trans (sub_le_self _ hτ.le)⟩ 0
      le_rfl (secant_zero K z)
    rw [sub_zero, abs_of_nonneg a.property.1] at hp0
    rw [abs_of_nonpos (sub_nonpos.mpr a.property.2),neg_sub] at hp1
    constructor
    · intro ha
      rw [abs_of_nonpos (sub_nonpos.mpr ha),neg_sub] at hp2
      exact ⟨hp0.le,le_sub_iff_add_le'.mp hp2.le⟩
    · intro ha
      rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hp2
      exact ⟨le_sub_iff_add_le'.mp hp2.le,le_sub_iff_add_le'.mp hp1.le⟩
  · obtain ⟨F,g0,g1,hF⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_cthickening isClosed_cthickening sep
    refine ⟨F,F.continuous,hF,?_⟩
    intro z a b ha hb x
    have near (y : Space) (le : dist x y ≤ 2*σ) :
        dist (fieldKey K z x) (fieldKey K z y) ≤ η := by
      simp only [fieldKey,Prod.dist_eq,dist_self,max_le_iff]
      have hση : σ ≤ η/2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨hη.le,hη.le,by linarith only [le,hση]⟩
    exact ⟨fun le => g0 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g ha) (near _ le)),
      fun le => g1 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g hb) (near _ le))⟩

/-- The projected marks are defined with closed *trimmed* arcs.
We show below that the trimming removes no hit after the cutoff. -/
def marked (C : Set (Base τ × Time)) (R : Base τ → ℝ → Space) (f : Base τ → ℝ) :
    Set (Base τ) :=
  Prod.fst '' hitSet C (travel K) R f (diam (range K.curve) + 2)

theorem marked_iff {C : Set (Base τ × Time)} {R : Base τ → ℝ → Space} {f : Base τ → ℝ}
    {z : Base τ} :
    z ∈ marked K C R f ↔
      ∃ t ∈ Icc (f z) (diam (range K.curve) + 2), ∃ a, (z,a) ∈ C ∧ R z t = travel K (z,a) := by
  constructor
  · rintro ⟨⟨z,t⟩,⟨ht,h⟩,rfl⟩
    exact ⟨t,ht,h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨(z,t),⟨ht,h⟩,rfl⟩

theorem travel_surj (z : Base τ) (x : Space) (hx : x ∈ range K.curve) :
    ∃ a, x = travel K (z,a) := by
  rw [← K.periodic.image_Icc zero_lt_one z.1.val] at hx
  obtain ⟨t,⟨l,u⟩,rfl⟩ := hx
  refine ⟨⟨t-z.1.val,sub_nonneg.mpr l,sub_le_iff_le_add'.mpr u⟩,?_⟩
  change K.curve t = K.curve (z.1.val + (t-z.1.val))
  rw [add_sub_cancel]

end Tame.Ray
end
end

/-! ## Tame.Four -/
section

/-!
# A fourth departure from the plane

The fixed three vertices may be collinear. The exchange of a signed column
moves one of the old active points into the fixed triple. The two common
fixed points determine the same line in each of the three alternatives.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

theorem injective : Function.Injective R.P := by
  have sep (r s : Fin 6) (hrs : r < s) : K.curve (R.t r) ≠ K.curve (R.t s) :=
    Ray.knot_distinct K (R.ord hrs) (lt_of_le_of_lt (R.ord.monotone (show s ≤ 5 from Fin.le_last s))
      (lt_of_lt_of_le R.width (add_le_add_left (R.ord.monotone (Fin.zero_le r)) _)))
  intro i j eq
  obtain ⟨r,rfl⟩ := cyclicIndex_bijective.2 i
  obtain ⟨s,rfl⟩ := cyclicIndex_bijective.2 j
  rw [R.at_time,R.at_time] at eq
  rcases lt_trichotomy r s with e|e|e
  · exact (sep r s e eq).elim
  · rw [e]
  · exact (sep s r e eq.symm).elim

/-- Signs can be specified in column order, independently of cyclic labeling. -/
def Offers (i : Fin 6) (a : ℝ) : Prop := ∀ r, cyclicIndex r = i → R.Occurs r a

def TwoSided (i : Fin 6) : Prop := R.Offers i 1 ∧ R.Offers i (-1)

theorem either_sign {i : Fin 6} (two : R.TwoSided i) {s : ℝ} (ne : s ≠ 0) :
    R.Offers i s := by
  intro r eq
  rcases lt_or_gt_of_ne ne with h|h
  · apply (two.2 r eq).mono
    intro x hx
    simp only [mul_neg_one,neg_pos] at hx
    exact mul_pos_of_neg_of_neg hx h
  · apply (two.1 r eq).mono
    intro x hx
    rw [mul_one] at hx
    exact mul_pos hx h

/-- An explicit statement of the geometric exchange property. -/
def SpanExchange : Prop :=
  ∀ i j k l : Fin 6, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ¬ Transverse R.P R.n i j k → Transverse R.P R.n i j l

theorem four_of_exchange (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (geom : R.SpanExchange)
    {sg : Fin 6 → ℝ} {u y z l : Fin 6}
    (D : Dependence (changed p b d v w) sg u y z)
    (ul : u ≠ l) (yl : y ≠ l) (zl : z ≠ l) (sl : sg l ≠ 0)
    (su : R.Offers u (sg u)) (sy : R.Offers y (sg y)) (sz : R.Offers z (sg z))
    (so : R.Offers l (sg l)) : Minor.HasCertificate K := by
  have card : 1 < ({l,u,y,z} : Finset (Fin 6))ᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have e := Finset.card_insert_le l ({u,y,z} : Finset (Fin 6))
    have h : ({u,y,z} : Finset (Fin 6)).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp card
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj
  obtain ⟨il,iu,iy,iz⟩ := hi
  obtain ⟨jl,ju,jy,jz⟩ := hj
  have finish {a c e k : Fin 6} (dep : Dependence (changed p b d v w) sg a c e)
      (sa : R.Offers a (sg a)) (sc : R.Offers c (sg c)) (se : R.Offers e (sg e))
      (disjoint : ∀ x ∈ ({i,j,k} : Set (Fin 6)), x ∉ ({a,c,e} : Set (Fin 6)))
      (span : Transverse R.P R.n i j k) : Minor.HasCertificate K := by
    refine R.of_dependence model hb hd dep ?_ disjoint span
    intro r mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with h|h|h
    · rw [h]; exact sa r h
    · rw [h]; exact sc r h
    · rw [h]; exact se r h
  have uy := D.uv
  have uz := D.uw
  have yz := D.vw
  by_cases span : Transverse R.P R.n i j l
  · refine finish D su sy sz ?_ span
    simp [iu,iy,iz,ju,jy,jz,ul.symm,yl.symm,zl.symm]
  rcases D.exchange sec ul yl zl sl with d' | d' | d'
  · refine finish (Classical.choice d') su sy so ?_ (geom i j l z ij il iz jl jz zl.symm span)
    simp [iu,iy,il,ju,jy,jl,uz.symm,yz.symm,zl]
  · refine finish (Classical.choice d') sy sz so ?_ (geom i j l u ij il iu jl ju ul.symm span)
    simp [iy,iz,il,jy,jz,jl,uy,uz,ul]
  · refine finish (Classical.choice d') sz su so ?_ (geom i j l y ij il iy jl jy yl.symm span)
    simp [iz,iu,il,jz,ju,jl,yz,uy.symm,yl]

end
end Tame.Lift.Record
end

/-! ## Tame.Departure -/
section

/-!
# A geometric sufficient condition on the original knot

Three two-sided contacts and a fourth departure suffice at a planar
record of rank two. Which three labels complement the chosen contacts
does not matter. In particular, they may be collinear.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

def RankTwo : Prop := ∃ i j k, Transverse R.P R.n i j k

theorem spanExchange (hb : b ≠ 0) (hd : d ≠ 0) (sec : Sectors (changed p b d v w))
    (rank : R.RankTwo) : R.SpanExchange := by
  intro i j k l
  exact exchange_transverse hb hd sec R.f R.projection R.injective R.unit R.plane rank

end
end Tame.Lift.Record
end

/-! ## Tame.Reduction -/
section

/-! # Pulling a model certificate back to six parameters of the knot -/
namespace Tame.Lift
open Model
noncomputable section
variable {p b d : ℝ} {v w : Point}

theorem of_invertible_image (K : Knot) (model : ModelCertificate p v w)
    (t : Fin 6 → ℝ) (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (e : Space ≃ᵃ[ℝ] Space)
    (hit : ∀ i, e (modelSpaceVertex p v w (cyclicIndex i)) = K.curve (t i)) :
    Minor.HasCertificate K := by
  unfold ModelCertificate at model
  have type : Minor.Certified (K.curve ∘ t) := by
    simpa only [Function.comp_def,hit] using model.affine e
  exact Minor.of_cyclic K t ord width type

end
end Tame.Lift
end

/-! ## Tame.FrameMap -/
section

/-!
# The spatial frame at split endpoints

Section 2 of the manuscript assigns a spatial position to each of the four
frame vertices. The corresponding affine map is defined even for dependent
endpoints. The two additional points can be moved independently in model
coordinates. Only the unperturbed ray formulas use nonzero stations.
-/

namespace Tame.Lift
open Model
noncomputable section

variable (A U W Z : Space) (p : ℝ)

/-- The linear part has exactly the direction space of the assigned frame.
The equality also covers the coplanar and collinear cases. -/
theorem frameMap_range :
    LinearMap.range (frameMap A U W Z p).linear =
      Submodule.span ℝ {U-A, W-A, Z-A} := by
  let M := Submodule.span ℝ {U-A, W-A, Z-A}
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have mem (y : Space) : frameMap A U W Z p y - A ∈ M :=
      frameMap_mem A U W Z p M y A (by simp)
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    have h := (frameMap A U W Z p).linear_apply_vsub x 0
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at h
    rw [h]
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem (mem x) (mem 0)
  · let Q := modelSpaceVertex p (0,0,0) (0,0,0)
    have mem (r : Fin 6) : framePoints A U W Z p (0,0,0) (0,0,0) r - A ∈
        LinearMap.range (frameMap A U W Z p).linear := by
      refine ⟨Q r - Q 4, ?_⟩
      have h := (frameMap A U W Z p).linearMap_vsub (Q r) (Q 4)
      rw [vsub_eq_sub, vsub_eq_sub] at h
      simp only [Q, frameMap_projection] at h
      exact h
    apply Submodule.span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨mem 1, Set.insert_subset_iff.mpr
      ⟨mem 3, Set.singleton_subset_iff.mpr (mem 2)⟩⟩

theorem frameMap_bijective_iff :
    Function.Bijective (frameMap A U W Z p) ↔
      Submodule.span ℝ {U-A, W-A, Z-A} = ⊤ := by
  rw [← frameMap_range, LinearMap.range_eq_top, ← AffineMap.linear_bijective_iff]
  exact ⟨fun h => h.2, fun h => ⟨LinearMap.injective_iff_surjective.mpr h, h⟩⟩

/-- Coplanarity only has to be checked at the four endpoints. -/
theorem frameMap_plane {H : Space →ₗ[ℝ] ℝ} {a : ℝ}
    (hA : H A = a) (hU : H U = a) (hW : H W = a) (hZ : H Z = a) (q : Point) :
    H (frameMap A U W Z p (toSpace q)) = a := by
  have mem := frameMap_mem A U W Z p H.ker (toSpace q) A
    (by simp) (by simp [hU,hA]) (by simp [hW,hA]) (by simp [hZ,hA])
  simpa only [LinearMap.mem_ker, map_sub, hA, sub_eq_zero] using mem

/-- The two non-frame vertices determine the six images, in cyclic order. -/
theorem frame_order {p : ℝ} {v w : Point} (P : Fin 6 → Space)
    (red : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace v) = P 2)
    (blue : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace w) = P 5) (i : Fin 6) :
    framePoints (P 0) (P 1) (P 3) (P 4) p v w (cyclicIndex i) = P i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl, rfl, red, rfl, rfl, blue⟩

theorem frame_image {p : ℝ} {v w : Point} (P : Fin 6 → Space)
    (red : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace v) = P 2)
    (blue : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace w) = P 5) (i : Fin 6) :
    frameMap (P 0) (P 1) (P 3) (P 4) p (modelSpaceVertex p v w (cyclicIndex i)) = P i :=
  (frameMap_projection _ _ _ _ _ _ _ _).trans (frame_order P red blue i)

section Inscribed
variable (K : Knot) (t : Fin 6 → ℝ)

local notation "A₀" => K.curve (t 0)
local notation "U₀" => K.curve (t 1)
local notation "W₀" => K.curve (t 3)
local notation "Z₀" => K.curve (t 4)

/-- Take the four endpoints from the prescribed traversal of the source. -/
def knotFrame (p : ℝ) : Space →ᵃ[ℝ] Space := frameMap A₀ U₀ W₀ Z₀ p

variable {p : ℝ} {v w : Point}

theorem frame_at_time
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) (i : Fin 6) :
    framePoints A₀ U₀ W₀ Z₀ p v w (cyclicIndex i) = K.curve (t i) :=
  frame_order (K.curve ∘ t) red blue i

/-- For arbitrary changed triples, two hit equations suffice when the
split endpoints span space. The model trefoil is an explicit input. -/
theorem of_spanning_frame (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (span : Submodule.span ℝ {U₀-A₀, W₀-A₀, Z₀-A₀} = ⊤)
    (model : ModelCertificate p v w)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    Minor.HasCertificate K := by
  have bij := (frameMap_bijective_iff A₀ U₀ W₀ Z₀ p).mpr span
  apply of_invertible_image K model t ord width (AffineEquiv.ofBijective bij)
  exact frame_image (K.curve ∘ t) red blue

/-- For the planar branch, build the projection record from the same two hit
equations, a plane containing the four endpoints and a transverse direction. -/
def recordOfFrame (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5))
    {H : Space →ₗ[ℝ] ℝ} {a : ℝ} {n : Space} (unit : H n = 1)
    (hA : H A₀ = a) (hU : H U₀ = a) (hW : H W₀ = a) (hZ : H Z₀ = a) :
    Record K p v w where
  t := t
  ord := ord
  width := width
  P := framePoints A₀ U₀ W₀ Z₀ p v w
  at_time := frame_at_time K t red blue
  f := knotFrame K t p
  projection := frameMap_projection A₀ U₀ W₀ Z₀ p v w
  H := H
  a := a
  n := n
  unit := unit
  plane r := by
    rw [← frameMap_projection]
    exact frameMap_plane A₀ U₀ W₀ Z₀ p hA hU hW hZ _

/-- Any two ordered hits in a model trefoil frame give the conclusion or
a planar record with the original parameters and projection. No plane or
normal needs to be supplied. The latter case includes collinear records. -/
theorem hexagon_or_frame_record (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (model : ModelCertificate p v w)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    Minor.HasCertificate K ∨
      ∃ R : Record K p v w, R.t = t ∧ R.f = knotFrame K t p ∧
        R.P = framePoints A₀ U₀ W₀ Z₀ p v w := by
  let M := Submodule.span ℝ {U₀-A₀, W₀-A₀, Z₀-A₀}
  by_cases span : M = ⊤
  · exact Or.inl (of_spanning_frame K t ord width span model red blue)
  right
  obtain ⟨n,hn⟩ : ∃ n : Space, n ∉ M := by
    by_contra! h
    exact span (top_unique (fun x _ => h x))
  have hn' : M.mkQ n ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero M).mp h)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hn'
  let H := φ.comp M.mkQ
  have eq (x : Space) (hx : x-A₀ ∈ M) : H x = H A₀ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    have h : M.mkQ (x-A₀) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hx
    change φ (M.mkQ (x-A₀)) = 0
    rw [h, map_zero]
  exact ⟨recordOfFrame K t ord width red blue (H := H) (n := n) hφ rfl
    (eq U₀ (Submodule.subset_span (by simp))) (eq W₀ (Submodule.subset_span (by simp)))
    (eq Z₀ (Submodule.subset_span (by simp))), rfl, rfl, rfl⟩

end Inscribed
end
end Tame.Lift
end

/-! ## Tame.RayEnd -/
section

/-!
# From unmarked bases to a contraction

A changed ray can be extended beyond the final station by keeping its last
displacement fixed. This gives a continuous family of escaping paths,
including when a mark accumulates arbitrarily close to an unmarked base.
For the inner part of the path, scale the displacement from zero to one
while travelling to the cutoff station. This stays inside the tube.
-/
namespace Tame.Ray
open Set Metric Filter Topology
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ} {R : Base τ → ℝ → Space}

def lastStation := diam (range K.curve) + 2

def Tube (ρ : ℝ) := {x : Space | ∃ y ∈ range K.curve, dist x y < 2 * ρ}

def outside (R : Base τ → ℝ → Space) (z : Base τ) (r : ℝ) :=
  let u := min r (lastStation K)
  secant K z r + (R z u - secant K z u)

def inside (R : Base τ → ℝ → Space) (f : Base τ → ℝ) (z : Base τ) (s : Time) :=
  let r := s.val * f z
  secant K z r + s.val • (R z r - secant K z r)

theorem outside_eq (z : Base τ) {r : ℝ} (hr : r ≤ lastStation K) :
    outside K R z r = R z r := by
  simp only [outside,min_eq_left hr]
  abel

theorem outside_close (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K),
    dist (R z t) (secant K z t) ≤ σ) (z : Base τ) {r : ℝ} (hr : 0 ≤ r) :
    dist (outside K R z r) (secant K z r) ≤ σ := by
  let u := min r (lastStation K)
  have hM : 0 ≤ lastStation K := add_nonneg diam_nonneg (by norm_num)
  have h := hclose z u ⟨le_min hr hM, min_le_right _ _⟩
  simpa only [outside, u, dist_eq_norm, add_sub_cancel_left] using h

theorem outside_bound (m : Margins K ρ τ σ)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (z : Base τ) {r : ℝ} (hr : 0 ≤ r) {y : Space} (hy : y ∈ range K.curve) :
    r ≤ σ + dist (outside K R z r) y + diam (range K.curve) := by
  have h := dist_triangle (secant K z r) (outside K R z r) (secant K z 0)
  rw [(secant_isometry K m.tau_pos z).dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hr,
    dist_comm (secant K z r) (outside K R z r)] at h
  have hh := dist_triangle (outside K R z r) y (secant K z 0)
  have hk := dist_le_diam_of_mem (knot_compact K).isBounded hy (secant_mem K z)
  linarith [outside_close K hclose z hr]

theorem outside_avoids (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    {z : Base τ}
    (hu : z ∉ marked K (red τ) R f ∪ marked K (blue τ) R f)
    {r : ℝ} (hr : f z ≤ r) : outside K R z r ∉ range K.curve := by
  intro hit
  rcases le_or_gt r (lastStation K) with le|gt
  · rw [outside_eq K z le] at hit
    obtain ⟨a,ha⟩ := travel_surj K z _ hit
    have pos := (hf.bounds z).1.le.trans hr
    have trim := m.trim z a r pos (hf.counted z r hr) (ha ▸ hclose z r ⟨pos,le⟩)
    apply hu
    rcases le_total a.val z.2.val with h|h
    · exact Or.inl ((marked_iff K).mpr ⟨r,⟨hr,le⟩,a,trim.1 h,ha⟩)
    · exact Or.inr ((marked_iff K).mpr ⟨r,⟨hr,le⟩,a,trim.2 h,ha⟩)
  · have h := outside_bound K m hclose z ((hf.bounds z).1.le.trans hr) hit
    rw [dist_self] at h
    unfold lastStation at gt
    linarith [m.sigma_small]

theorem inside_mem (m : Margins K ρ τ σ) (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (z : Base τ) (s : Time) : inside K R f z s ∈ Tube K ρ := by
  let r := s.val * f z
  have hr : r ∈ Icc 0 (f z) :=
    ⟨mul_nonneg s.property.1 (hf.bounds z).1.le,
      mul_le_of_le_one_left (hf.bounds z).1.le s.property.2⟩
  apply hf.tube z r hr
  have h := hclose z r ⟨hr.1,hr.2.trans (hf.bounds z).2.le⟩
  change dist (secant K z r + s.val • (R z r - secant K z r)) (secant K z r) ≤ _
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg s.property.1,← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg s.property.2).trans (h.trans m.sigma_small)

theorem inside_zero (z : Base τ) : inside K R f z 0 = second K z := by simp [inside]

theorem inside_one (z : Base τ) : inside K R f z 1 = R z (f z) := by
  simp [inside]

/-- The representatives z may jump across the identified vertical edges.
Only continuity of the geometric data on the parameter space is used. -/
structure Lifted {X : Type*} [TopologicalSpace X] (R : Base τ → ℝ → Space)
    (f : Base τ → ℝ) (z : X → Base τ) : Prop where
  cS : Continuous (fun p : X × ℝ => secant K (z p.1) p.2)
  cR : Continuous (fun p : X × ℝ => R (z p.1) p.2)
  cf : Continuous (fun x => f (z x))

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ}

open scoped OnePoint

/-- Compactify the ruling parameter. The terminal point is the common
point at infinity in the one-point compactification of three-space. -/
def escape (R : Base τ → ℝ → Space) (f : Base τ → ℝ)
    (z : Base τ) (s : Time) : OnePoint Space :=
  if s.val = 1 then ∞ else ↑(outside K R z (f z + s.val / (1-s.val)))

theorem escape_zero (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (z : Base τ) : escape K R f z 0 = ↑(R z (f z)) := by
  simpa [escape] using congrArg OnePoint.some (outside_eq K (R := R) z (hf.bounds z).2.le)

theorem escape_one (z : Base τ) : escape K R f z 1 = ∞ := by simp [escape]

theorem escape_avoids (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    {z : Base τ}
    (hu : z ∉ marked K (red τ) R f ∪ marked K (blue τ) R f)
    (s : Time) : escape K R f z s ∉ OnePoint.some '' range K.curve := by
  unfold escape
  split
  · exact OnePoint.infty_notMem_image_coe
  · have hr : f z ≤ f z + s.val / (1 - s.val) :=
      le_add_of_nonneg_right (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))
    rintro ⟨x,hx,he⟩
    exact outside_avoids K m hs hf hclose hu hr (OnePoint.coe_injective he ▸ hx)

def wrap (a : ℝ) : Time := ⟨Int.fract a,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem wrap_add (a : ℝ) (n : ℤ) : wrap (a + n) = wrap a :=
  Subtype.ext (Int.fract_add_intCast a n)

theorem continuous_wrap {Y : Type*} [TopologicalSpace Y] {a : X → ℝ}
    {g : X × Time → Y} (ha : Continuous a) (hg : Continuous g)
    (he : ∀ x, g (x,0) = g (x,1)) :
    Continuous fun x => g (x,wrap (a x)) := by
  let P := projIcc (0 : ℝ) 1 zero_le_one
  have hp (u : Time) : P u.val = u := projIcc_of_mem _ u.property
  have h : Continuous (fun q : X × ℝ => g (q.1,P q.2)) :=
    hg.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have H : Continuous (fun x => g (x,P (Int.fract (a x)))) := by
    apply ContinuousOn.comp_fract (f := fun x r => g (x,P r)) h.continuousOn ha
    intro x
    rw [show P 0 = 0 from hp 0,show P 1 = 1 from hp 1,he]
  exact H.congr (fun x => congrArg (fun y => g (x,y)) (hp (wrap (a x))))

def loopBase (a : X → ℝ) (d : X → Icc τ (1-τ)) (x : X) : Base τ :=
  (wrap (a x),d x)

theorem loop_lifted (ht : 0 < τ) (cR : Continuous R.uncurry)
    (eR : ∀ d, R (topEdge d) = R (bottom d))
    (cf : Continuous f) (ef : ∀ d, f (topEdge d) = f (bottom d))
    {a : X → ℝ} {d : X → Icc τ (1-τ)} (ha : Continuous a) (hd : Continuous d) :
    Lifted K R f (loopBase a d) := by
  have aux (S : Base τ → ℝ → Space) (c : Continuous S.uncurry)
      (e : ∀ d, S (topEdge d) = S (bottom d)) :
      Continuous fun p : X × ℝ => S (loopBase a d p.1) p.2 := by
    apply continuous_wrap (g := fun q : (X × ℝ) × Time => S (q.2,d q.1.1) q.1.2)
      (ha.comp continuous_fst)
    · exact c.comp ((continuous_snd.prodMk (hd.comp continuous_fst.fst)).prodMk continuous_fst.snd)
    · exact fun p => congrFun (e (d p.1)).symm p.2
  refine ⟨aux _ (secant_continuous K ht) (secant_periodic K),aux _ cR eR,?_⟩
  apply continuous_wrap (g := fun q : X × Time => f (q.2,d q.1)) ha
  · exact cf.comp (continuous_snd.prodMk (hd.comp continuous_fst))
  · exact fun x => (ef (d x)).symm

end
end Tame.Ray
end

/-! ## Tame.Annulus -/
section

/-! # Marked hits agree at the two ends of the period. -/
namespace Tame.Ray
open Set
noncomputable section
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ} {R : Base τ → ℝ → Space}

theorem marked_periodic (ef : ∀ d, f (topEdge d) = f (bottom d))
    (eR : ∀ d, R (topEdge d) = R (bottom d))
    {C : Set (Base τ × Time)} (d : Icc τ (1-τ))
    (eC : ∀ t, (topEdge d,t) ∈ C ↔ (bottom d,t) ∈ C) :
    bottom d ∈ marked K C R f ↔ topEdge d ∈ marked K C R f := by
  have eq (a : Time) : travel K (topEdge d,a) = travel K (bottom d,a) := by
    simpa [travel,topEdge,bottom,add_comm] using K.periodic a.val
  simp only [marked_iff K, ef, eR, eq, eC]

end
end Tame.Ray
end

/-! ## Tame.BoxRay -/
section

/-!
# Rays with auxiliary parameters

The cutoff still depends only on the two points of the knot. The perturbed
rays are allowed to vary jointly with an arbitrary topological parameter.
An unmarked loop may vary that parameter as it winds around the annulus.
-/
namespace Tame.Ray.Box
open Set Metric Filter Topology
open scoped OnePoint
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {P : Type*} [TopologicalSpace P] {R : Base τ × P → ℝ → Space}

/-- Freeze the auxiliary parameters, keeping the two knot parameters free. -/
def slice (R : Base τ × P → ℝ → Space) (u : P) (z : Base τ) := R (z,u)

/-- Both colors are defined on the full parameter product. -/
def marks (C : Set (Base τ × Time)) (R : Base τ × P → ℝ → Space)
    (f : Base τ → ℝ) : Set (Base τ × P) :=
  {p | p.1 ∈ marked K C (slice R p.2) f}

theorem marks_closed [CompactSpace P] [T2Space P] {C : Set (Base τ × Time)}
    (hC : IsClosed C) (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (cR : Continuous R.uncurry) : IsClosed (marks K C R f) := by
  let π (p : (Base τ × P) × Time) := (p.1.1,p.2)
  have cπ : Continuous π := continuous_fst.fst.prodMk continuous_snd
  let E := hitSet (π ⁻¹' C) (travel K ∘ π) R (f ∘ Prod.fst) (lastStation K)
  have compact : IsCompact E :=
    compact_hits (hC.preimage cπ) ((travel_continuous K).comp cπ) cR
      (hf.continuous.comp continuous_fst) (fun p => (hf.bounds p.1).1.le) _
  have eq : marks K C R f = Prod.fst '' E := by
    ext p
    change p.1 ∈ marked K C (slice R p.2) f ↔ _
    rw [marked_iff]
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨(p,r),⟨hr,h⟩,rfl⟩
    · rintro ⟨⟨p,r⟩,⟨hr,h⟩,rfl⟩
      exact ⟨r,hr,h⟩
  rw [eq]
  exact (compact.image continuous_fst).isClosed

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ} {u : X → P}

end
end Tame.Ray.Box
end

/-! ## Tame.CubeMesh -/
section

/-!
# Small cells and paths in the parameter cube

The index certifying local constancy can vary from cell to cell. A
Lebesgue number gives a common spacing in every coordinate. The grid
is defined on all natural indices by stopping at the upper face.
-/
namespace Tame.Grid
open Set Filter Topology
variable {ι : Type} [Fintype ι]

theorem mesh_monotone {R : Type} (g : ι → (ι → Time) → R)
    (locality : ∀ x : ι → Time, ∃ i : ι, ∀ᶠ y in 𝓝 x, g i y = g i x) :
    ∃ (N : ℕ) (t : ℕ → Time), t 0 = 0 ∧ Monotone t ∧ (∀ n ≥ N, t n = 1) ∧
      ∀ p : ι → ℕ, ∃ i, ∀ q : ι → ℕ, (∀ j, p j ≤ q j ∧ q j ≤ p j + 1) →
        g i (t ∘ q) = g i (t ∘ p) := by
  choose idx hidx using locality
  let U (x : ι → Time) := interior {y | g (idx x) y = g (idx x) x}
  have cover : univ ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hidx x)⟩
  obtain ⟨δ,pos,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ => isOpen_interior) cover
  have h : (0:ℝ) ≤ 1 := zero_le_one
  have step := half_pos pos
  let t := Icc.addNSMul h (δ / 2)
  have mono : Monotone t := Icc.monotone_addNSMul h step.le
  obtain ⟨N,stop⟩ := Icc.addNSMul_eq_right h step
  refine ⟨N,t,Subtype.ext (Icc.addNSMul_zero h),mono,
    fun n hn => Subtype.ext (stop n hn),?_⟩
  intro p
  obtain ⟨x,sub⟩ := ball (t ∘ p) trivial
  have eq (y) (hy : dist y (t ∘ p) < δ) : g (idx x) y = g (idx x) x :=
    show y ∈ {z | g (idx x) z = g (idx x) x} from interior_subset (sub (Metric.mem_ball.mpr hy))
  refine ⟨idx x, fun q hq => (eq (t ∘ q) ?_).trans (eq _ (by simpa using pos)).symm⟩
  apply (dist_pi_lt_iff pos).mpr
  intro j
  have range : t (q j) ∈ Icc (t (p j)) (t (p j + 1)) :=
    ⟨mono (hq j).1,mono (hq j).2⟩
  exact (Icc.abs_sub_addNSMul_le h step.le _ range).trans_lt (half_lt_self pos)

theorem mesh {R : Type} (g : ι → (ι → Time) → R)
    (locality : ∀ x : ι → Time, ∃ i : ι, ∀ᶠ y in 𝓝 x, g i y = g i x) :
    ∃ (N : ℕ) (t : ℕ → Time), t 0 = 0 ∧ t N = 1 ∧
      ∀ p : ι → ℕ, ∃ i, ∀ q : ι → ℕ, (∀ j, p j ≤ q j ∧ q j ≤ p j + 1) →
        g i (t ∘ q) = g i (t ∘ p) := by
  obtain ⟨N,t,ht,_,stop,cell⟩ := mesh_monotone g locality
  exact ⟨N,t,ht,stop N le_rfl,cell⟩

/-- Coordinate interpolation stays in every open ball about its starting point
that contains its target, including at the boundary of the parameter cube. -/
theorem local_join {U : Set (ι → Time)} (op : IsOpen U) {x : ι → Time} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, JoinedIn U x y := by
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x pos] with y hy
  let f (t : unitInterval) (i : ι) := Icc.convexComb (x i) (y i) t
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    unfold f Icc.convexComb
    fun_prop
  let path : Path x y := ⟨⟨f,cf⟩,by ext i; simp [f],by ext i; simp [f]⟩
  refine ⟨path,fun t => sub (Metric.mem_ball.mpr ?_)⟩
  apply (dist_pi_lt_iff pos).mpr
  intro i
  have close := (dist_pi_lt_iff pos).mp (Metric.mem_ball.mp hy) i
  change dist (Icc.convexComb (x i) (y i) t) (x i) < δ
  rw [Subtype.dist_eq,Real.dist_eq,Icc.coe_convexComb,
    show (1 - (t:ℝ)) * (x i : ℝ) + (t:ℝ) * (y i : ℝ) - (x i : ℝ) =
      (t:ℝ) * ((y i : ℝ) - (x i : ℝ)) by ring,
    abs_mul,abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt close

end Tame.Grid
end

/-! ## Tame.BoxColor -/
section


/-!
# Periodic labels and colors over a box

The first coordinate is identified at its endpoints. The remaining face
has one distinguished interval and an extra family of interval coordinates.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

abbrev Face (ι : Type) := Time × (ι → Time)
abbrev Sq (ι : Type) := Time × Face ι
abbrev Strip (ι : Type) := ℝ × Face ι

variable {ι : Type}

def shift (n : ℤ) (p : Strip ι) : Strip ι := (p.1+n,p.2)

@[simp] theorem shift_zero (p : Strip ι) : shift 0 p = p := by simp [shift]

theorem shift_add (i j : ℤ) (p : Strip ι) : shift i (shift j p) = shift (j+i) p := by
  simp [shift,add_assoc]

def Seam (A : Set (Sq ι)) : Prop := ∀ y, (0,y) ∈ A ↔ (1,y) ∈ A

theorem Seam.wrap_mem {A : Set (Sq ι)} (sa : Seam A) (x : Time) (y : Face ι) :
    (wrap x.val,y) ∈ A ↔ (x,y) ∈ A := by
  rcases x.property.2.eq_or_lt with eq|lt
  · have e : x = 1 := Subtype.ext eq
    subst x
    rw [show wrap (1 : Time).val = 0 from Subtype.ext Int.fract_one]
    exact sa y
  · rw [show wrap x.val = x from Subtype.ext (Int.fract_eq_self.mpr ⟨x.property.1,lt⟩)]

/-- Separate the two closed sets after identifying the endpoints of the first interval. -/
theorem coloring {A B : Set (Sq ι)}
    (ha : IsClosed A) (hb : IsClosed B) (sa : Seam A) (sb : Seam B)
    (dis : Disjoint A B) :
    ∃ g : Sq ι → ℝ, Continuous g ∧ (∀ y, g (0,y) = g (1,y)) ∧
      (∀ p ∈ A, g p < 0) ∧ (∀ p ∈ B, 0 < g p) := by
  let q (p : Sq ι) := ((p.1.val : AddCircle (1:ℝ)),p.2)
  have cq : Continuous q :=
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst.subtype_val).prodMk continuous_snd
  have sep : Disjoint (q '' A) (q '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨x,u⟩,hx,e⟩ ⟨⟨y,v⟩,hy,rfl⟩
    obtain ⟨eq,rfl⟩ := Prod.mk.inj e
    have mem (t : ℝ) : Int.fract t ∈ Ico 0 (0+1) := by
      rw [zero_add]
      exact ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
    have same : wrap x.val = wrap y.val := Subtype.ext
      ((AddCircle.injOn_coe_Ico (1:ℝ) 0) (mem _) (mem _)
        ((AddCircle.coe_fract _).trans (eq.trans (AddCircle.coe_fract _).symm)))
    have h := (sa.wrap_mem x _).mpr hx
    rw [same] at h
    exact Set.disjoint_left.mp dis h ((sb.wrap_mem y _).mpr hy)
  obtain ⟨F,hA,hB,_⟩ := exists_continuous_zero_one_of_isClosed
    (ha.isCompact.image cq).isClosed (hb.isCompact.image cq).isClosed sep
  refine ⟨fun p => F (q p) - 1/2,(F.continuous.comp cq).sub continuous_const,?_,?_,?_⟩
  · intro y
    simp [q,AddCircle.coe_period (1:ℝ)]
  · intro p hp
    norm_num [hA (mem_image_of_mem q hp)]
  · intro p hp
    norm_num [hB (mem_image_of_mem q hp)]

def lift (p : Sq ι) : Strip ι := (p.1.val,p.2)

/-- Lifting a point of the complement preserves avoidance, including at
the endpoint where the fractional part wraps back to zero. -/
theorem up {A B : Set (Sq ι)} (sa : Seam A) (sb : Seam B)
    (p : Sq ι) (hp : p ∉ A ∪ B) :
    lift p ∈ {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B} := by
  change (wrap p.1.val,p.2) ∉ A ∪ B
  exact fun h => hp (h.imp (sa.wrap_mem _ _).mp (sb.wrap_mem _ _).mp)

end
end Tame.Ray.Box
end

/-! ## Tame.BoxSeparator -/
section

/-!
# A separator with arbitrary additional scalar constraints

If two closed marks miss each other at the common level, separate their
parts on that level together with the two whole rims. Use the sign of
this separator, the signs of the equations, and the parity of the lifted
component number as the colors of a cube. At every point one of these
colors is locally constant. The seam calculation rules this out.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι]

abbrev Dir (ι : Type) := Option (Option ι)

def pack (x : Dir ι → Time) : Sq ι :=
  (x none,x (some none),fun i => x (some (some i)))

omit [Fintype ι] in
lemma pack_cont : Continuous (pack (ι := ι)) :=
  (continuous_apply _).prodMk ((continuous_apply _).prodMk
    (continuous_pi (fun _ => continuous_apply _)))

end
end Tame.Ray.Box
end

/-! ## Tame.LineFamily -/
section

/-!
# Distance coordinates for all lines meeting the curve

Represent a line by a point on the knot and a unit direction. Redundant
parameters cost nothing and make compactness immediate. A real coordinate
cannot separate the points of a circle, so every line misses some point.
-/
namespace Tame.Ray
open Metric Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section

def axisLine (A n : Space) := {x | x - A ∈ Submodule.span ℝ {n}}

theorem axisLine_closed (A n : Space) : IsClosed (axisLine A n) :=
  (Submodule.span ℝ {n}).isClosed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)

theorem axisLine_nonempty (A n : Space) : (axisLine A n).Nonempty :=
  ⟨A,by simp [axisLine]⟩

theorem axis_distance (A n x : Space) (hn : ‖n‖ = 1) :
    infDist x (axisLine A n) = ‖x - A - ⟪x-A,n⟫ • n‖ := by
  let U := Submodule.span ℝ {n}
  have shift : Isometry (fun z : Space => z-A) :=
    Isometry.of_dist_eq fun x y => by simp [dist_eq_norm]
  have e : (fun z : Space => z-A) '' axisLine A n = (U : Set Space) :=
    Set.image_preimage_eq _ (fun v => ⟨v+A,add_sub_cancel_right v A⟩)
  rw [← infDist_image shift,e,← U.dist_starProjection_eq_infDist,dist_eq_norm]
  rw [Submodule.starProjection_unit_singleton ℝ hn,real_inner_comm]

/-- A real coordinate on a closed turn agrees at some opposite pair. -/
theorem half_turn {f : ℝ → ℝ} {a : ℝ} (cf : Continuous f) (p : 0 < a) (e : f (a+a) = f 0) :
    ∃ t ∈ Icc 0 a, f t = f (t+a) := by
  have c : Continuous (fun t => f (t+a)) := cf.comp (continuous_id.add continuous_const)
  rcases le_total (f 0) (f a) with le|le
  · exact isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le)
      cf.continuousOn c.continuousOn (by simpa using le) (e.trans_le le)
  exact isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.mpr p.le) (left_mem_Icc.mpr p.le)
    cf.continuousOn c.continuousOn (le.trans_eq e.symm) (by simpa using le)

theorem off_axis (K : Knot) (A n : Space) (hn : ‖n‖ = 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, K.curve s ∉ axisLine A n := by
  by_contra! all
  let f (s : ℝ) := ⟪K.curve s - A,n⟫
  have cf : Continuous f := (K.continuous.sub continuous_const).inner continuous_const
  have eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : K.curve s - A = f s • n := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (all s hs)
    unfold f
    rw [← hc,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    simp
  have close : f (1/2+1/2) = f 0 := by
    have e : K.curve 1 = K.curve 0 := by simpa using K.periodic 0
    norm_num [f,e]
  obtain ⟨s,⟨a,b⟩,e⟩ := half_turn cf (by norm_num) close
  exact knot_distinct K (show s < s+1/2 by linarith) (by linarith)
    (sub_left_inj.mp ((eq s ⟨a,by linarith⟩).trans
      ((congrArg (fun y : ℝ => y • n) e).trans (eq _ ⟨by linarith,by linarith⟩).symm)))

abbrev LineParam := Time × sphere (0 : Space) 1

def through (K : Knot) (l : LineParam) := axisLine (K.curve l.1) l.2

theorem unit_dir (l : LineParam) : ‖l.2.val‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using l.2.property

theorem continuous_axis_dist {X : Type*} [TopologicalSpace X] {a n y : X → Space}
    (ca : Continuous a) (cn : Continuous n) (unit : ∀ x, ‖n x‖ = 1) (cy : Continuous y) :
    Continuous (fun x => infDist (y x) (axisLine (a x) (n x))) := by
  simp_rw [fun x => axis_distance (a x) (n x) (y x) (unit x)]
  have cc := ((cy.sub ca).sub (((cy.sub ca).inner (𝕜 := ℝ) cn).smul cn)).norm
  simpa only [Pi.sub_apply,Pi.smul_apply] using! cc

theorem line_normalization (K : Knot) :
    Continuous (fun p : LineParam × ℝ => lineCoordinate K.curve (through K p.1) p.2) := by
  have c : Continuous (fun p : LineParam × ℝ => lineMass K.curve (through K p.1) p.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun l s => infDist (K.curve s) (through K l)) (μ := MeasureTheory.volume) (a₀ := 0)
      (continuous_axis_dist (K.continuous.comp continuous_fst.fst.subtype_val)
        continuous_fst.snd.subtype_val (fun p => unit_dir p.1) (K.continuous.comp continuous_snd))
  unfold lineCoordinate
  apply Continuous.div c
  · have h := c.comp (show Continuous (fun p : LineParam × ℝ => (p.1,(1 : ℝ))) from
      continuous_fst.prodMk continuous_const)
    simpa only [Function.comp_def] using h
  intro p
  exact (lineMass_pos K.continuous (L := through K p.1) (axisLine_closed _ _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir p.1))).ne'

theorem line_add_one (K : Knot) (l : LineParam) (t : ℝ) :
    lineCoordinate K.curve (through K l) (t+1) =
      lineCoordinate K.curve (through K l) t + 1 := by
  let d (s : ℝ) := infDist (K.curve s) (through K l)
  have c : Continuous d := (continuous_infDist_pt _).comp K.continuous
  have per (s) : d (s+1) = d s := by simp only [d,K.periodic s]
  have eq := primitive_sub c 1 (t+1)
  have trans := intervalIntegral.integral_comp_add_right (a := 0) (b := t) d 1
  simp only [per,zero_add] at trans
  rw [← trans] at eq
  change primitive d (t+1) - primitive d 1 = primitive d t at eq
  have pos : 0 < primitive d 1 := lineMass_pos K.continuous (axisLine_closed _ _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))
  change primitive d (t+1) / primitive d 1 = primitive d t / primitive d 1 + 1
  rw [sub_eq_iff_eq_add.mp eq,add_div,div_self pos.ne']

/-- The same radius works for both frame gaps, arbitrary lines meeting
the knot, and *all* admissible multipliers. It controls the whole boundary
strips, so it also bounds solutions away from the faces. -/
theorem gap_faces (K : Knot) {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∀ (l : LineParam) (t : ℝ), t ∈ Icc (0:ℝ) 2 →
      ∀ (h : ℝ), h ∈ Icc (0:ℝ) 1 → ∀ c ∈ Icc (3/4 : ℝ) (5/4),
      let g := lineCoordinate K.curve (through K l) (t+h) -
        lineCoordinate K.curve (through K l) t
      (h ≤ δ → g*c < lo) ∧ (1-δ ≤ h → hi < g*c) := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := LineParam × Icc (0:ℝ) 2 × Icc (3/4:ℝ) (5/4)
  let g (h : ℝ) (x : X) :=
    (lineCoordinate K.curve (through K x.1) (x.2.1.val+h) -
      lineCoordinate K.curve (through K x.1) x.2.1.val) * x.2.2.val
  have cg {f : ℝ × X → ℝ} (cf : Continuous f) : Continuous (fun x => g (f x) x.2) := by
    have l : Continuous (fun x : ℝ × X => x.2.1) := continuous_snd.fst
    have t : Continuous (fun x : ℝ × X => x.2.2.1.val) := continuous_snd.snd.fst.subtype_val
    exact (((line_normalization K).comp (l.prodMk (t.add cf))).sub
      ((line_normalization K).comp (l.prodMk t))).mul continuous_snd.snd.snd.subtype_val
  have near : ∀ᶠ h in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set X), g h x < lo ∧ hi < g (1-h) x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    refine ((cg continuous_fst).continuousAt.eventually_lt_const ?_).and
      ((cg (continuous_const.sub continuous_fst)).continuousAt.eventually_const_lt ?_)
    · simpa [g] using pos
    simpa [g,line_add_one] using small.trans_le (show 3/4 ≤ x.2.2.val from x.2.2.property.1)
  obtain ⟨δ,hd,all⟩ := nhdsGE_basis_Icc.mem_iff.mp
    (nhdsWithin_le_nhds (s := Ici 0) (inter_mem (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)) near))
  refine ⟨δ,hd,(all (right_mem_Icc.mpr hd.le)).1,?_⟩
  intro l t ht h hh c hc
  let x : X := (l,⟨t,ht⟩,⟨c,hc⟩)
  refine ⟨fun low => ((all ⟨hh.1,low⟩).2 x (mem_univ _)).1,fun high => ?_⟩
  have h' := ((all ⟨sub_nonneg.mpr hh.2,sub_le_comm.mp high⟩).2 x (mem_univ _)).2
  rw [sub_sub_cancel] at h'
  exact h'

end
end Tame.Ray
end

/-! ## Tame.StraightRecord -/
section

/-!
# Opposite hits on the unchanged secant

The signed station coordinate on the line is zero at the second
basepoint. The two hits are strictly beyond it. In knot order the
four contacts have stations minus the base length, r, zero, s.
-/
namespace Tame.Ray
open Set Metric
noncomputable section
variable {K : Knot} {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

structure Straight (K : Knot) {τ : ℝ} (z : Base τ) (a b : Time) (r s : ℝ) : Prop where
  positive : 0 < τ
  firstGap : 0 < a.val
  secondGap : a.val < z.2.val
  thirdGap : z.2.val < b.val
  fourthGap : b.val < 1
  distinct : r ≠ s
  redHit : secant K z r = travel K (z,a)
  blueHit : secant K z s = travel K (z,b)
  redProgress : 0 < progress (range K.curve) (secant K) z r
  blueProgress : 0 < progress (range K.curve) (secant K) z s

theorem station_segment (K : Knot) (z : Base τ) (x y : ℝ) :
    segment ℝ (secant K z x) (secant K z y) = secant K z '' uIcc x y := by
  rw [← segment_eq_uIcc,segment_eq_image',segment_eq_image',image_image]
  apply image_congr
  intro t _
  simp only [smul_eq_mul]
  unfold secant
  module

theorem station_pos (K : Knot) (ht : 0 < τ) {r : ℝ}
    (h : 0 < progress (range K.curve) (secant K) z r) : 0 < r := by
  by_contra! hn
  have m := progress_mono (K := range K.curve) (secant_isometry K ht z) hn
  rw [progress_zero] at m
  exact (not_lt.mpr m) h

theorem barrier (K : Knot) (ht : 0 < τ) {r x : ℝ}
    (h : 0 < progress (range K.curve) (secant K) z r) (hx : x ≤ 0) :
    ¬ segment ℝ (secant K z x) (secant K z r) ⊆ range K.curve := by
  rw [station_segment]
  intro sub
  have g := (primitive_eq_iff ((continuous_infDist_pt (range K.curve)).comp
    (secant_isometry K ht z).continuous) (fun _ => infDist_nonneg) (station_pos K ht h)).mpr
    (fun t ht' => infDist_zero_of_mem (sub (mem_image_of_mem _
      (mem_uIcc.mpr (Or.inl ⟨hx.trans ht'.1,ht'.2⟩)))))
  change progress (range K.curve) (secant K) z 0 = progress (range K.curve) (secant K) z r at g
  rw [progress_zero] at g
  exact h.ne g

end
end Tame.Ray
end

/-! ## Tame.ChordGap -/
section

/-!
# Interleaved contacts along a knot

The two closed arcs between the alternating parameters cover the knot
and meet only at their endpoints. Any connected subset of the knot
joining the remaining two parameters must pass through one endpoint.
-/
namespace Tame.Ray
open Set

theorem arc_pair_cover (K : Knot) {a b : ℝ} (ab : a < b) (ba : b < a+1) :
    range K.curve = K.curve '' Icc a b ∪ K.curve '' Icc b (a+1) := by
  rw [← image_union, Icc_union_Icc_eq_Icc ab.le ba.le, K.periodic.image_Icc zero_lt_one]

/-- Complementary closed arcs can only meet at their cuts. -/
theorem arc_pair_ends (K : Knot) {a b : ℝ} {y : Space} (h : y ∈ K.curve '' Icc a b)
    (k : y ∈ K.curve '' Icc b (a+1)) : y = K.curve a ∨ y = K.curve b := by
  obtain ⟨s,⟨sa,sb⟩,rfl⟩ := h
  obtain ⟨t,⟨bt,ta⟩,eq⟩ := k
  rcases sa.eq_or_lt with e|l
  · exact Or.inl (congrArg K.curve e.symm)
  rcases sb.eq_or_lt with e|r
  · exact Or.inr (congrArg K.curve e)
  exact (knot_distinct K (r.trans_le bt) (ta.trans_lt (add_lt_add_left l 1)) eq.symm).elim

theorem connected_gap (K : Knot) {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a + 1)
    {S : Set Space} (conn : IsPreconnected S) (sub : S ⊆ range K.curve)
    (ha : K.curve a ∈ S) (hc : K.curve c ∈ S) : K.curve b ∈ S ∨ K.curve d ∈ S := by
  let U := K.curve '' Icc b d
  let V := K.curve '' Icc d (b + 1)
  have cover : S ⊆ U ∪ V :=
    sub.trans (arc_pair_cover K (bc.trans cd) (da.trans (add_lt_add_left ab 1))).subset
  obtain ⟨x,hx,hu,hv⟩ := isPreconnected_closed_iff.mp conn U V
    (isCompact_Icc.image K.continuous).isClosed (isCompact_Icc.image K.continuous).isClosed
    cover ⟨_,hc,c,⟨bc.le,cd.le⟩,rfl⟩
      ⟨_,ha,a+1,⟨da.le,add_le_add_left ab.le 1⟩,K.periodic a⟩
  rcases arc_pair_ends K (a := b) (b := d) hu hv with rfl|rfl
  · exact Or.inl hx
  exact Or.inr hx

theorem chord_gap (K : Knot) {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a + 1)
    (sub : segment ℝ (K.curve a) (K.curve c) ⊆ range K.curve) :
    K.curve b ∈ segment ℝ (K.curve a) (K.curve c) ∨
    K.curve d ∈ segment ℝ (K.curve a) (K.curve c) :=
  connected_gap K ab bc cd da (convex_segment _ _).isPreconnected sub
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

end Tame.Ray
end

/-! ## Tame.FlatLift -/
section

/-!
# Moving one of three collinear fixed vertices

Keep a nonsingular lift with heights z, zero over two fixed points.
Let F be an affine function vanishing on the line of fixed points and
constant in the normal direction. If the third point moves to X in the
plane, the new height F(P) − F(X) z / zₖ is zero at all three fixed points.
This is an invertible affine change whenever X is off the line. The new
heights at the active points tend to their prescribed signed values.
-/

namespace Tame.Lift
open Model Filter Topology
noncomputable section

private theorem affine_add (F : Space →ᵃ[ℝ] ℝ) (p n : Space) (c : ℝ) :
    F (p + c • n) = F p + c * F.linear n := by
  rw [add_comm, ← vadd_eq_add, F.map_vadd, vadd_eq_add, map_smul, smul_eq_mul, add_comm]

/-- A change of height over the plane H = a, keeping planar coordinates. -/
theorem change_height (F : Space →ᵃ[ℝ] ℝ) {n : Space} (hf : F.linear n = 0)
    {H : Space →ₗ[ℝ] ℝ} {a r : ℝ} (hn : H n = 1) (hr : r ≠ 0) :
    ∃ e : Space ≃ᵃ[ℝ] Space, ∀ P : Space, H P = a → ∀ s : ℝ,
      e (P + s • n) = P + (F P + r * s) • n := by
  let G := F + (r-1) • (H.toAffineMap - AffineMap.const ℝ Space a)
  have ne : 1 + G.linear n ≠ 0 := by
    change 1 + (F.linear n + (r-1) * (H n - 0)) ≠ 0
    simpa [hf,hn] using hr
  refine ⟨AffineEquiv.ofBijective (Realization.height_bij ne),?_⟩
  intro P hp s
  change P + s • n + (F (P+s • n) + (r-1)*(H (P+s • n) - a)) • n = _
  rw [affine_add,hf,map_add,map_smul,smul_eq_mul,hp,hn]
  module

private theorem sign_trans {x y z : ℝ} (xy : 0 < x*y) (yz : 0 < y*z) : 0 < x*z := by
  rcases (mul_pos_iff.mp xy) with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact mul_pos hx (pos_of_mul_pos_right yz hy.le)
  · rcases mul_pos_iff.mp yz with ⟨h,_⟩|⟨_,hz⟩
    · exact (not_lt_of_ge hy.le h).elim
    · exact mul_pos_of_neg_of_neg hx hz

/-- One point may leave the line inside the plane. Only the signs at the
other points with nonzero F values are needed on the original curve. -/
theorem move_in_plane (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t)
    (width : t 5 < t 0 + 1) (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space)
    (hn : H n = 1) (plane : ∀ i, H (K.curve (t i)) = a)
    (F : Space →ᵃ[ℝ] ℝ) (hf : F.linear n = 0) (z : Fin 6 → ℝ)
    (base : Minor.Certified (fun i => K.curve (t i) + z i • n))
    (m : Fin 6) (nonzero : z m ≠ 0) (at_m : F (K.curve (t m)) = 0)
    (fixed : ∀ i, i ≠ m → F (K.curve (t i)) = 0 → z i = 0)
    (sides : ∀ i, F (K.curve (t i)) ≠ 0 →
      ∃ᶠ s in 𝓝 (t i), 0 < (H (K.curve s) - a) * F (K.curve (t i)))
    (movable : ∃ᶠ x in 𝓝 (t m), H (K.curve x) = a ∧ F (K.curve x) ≠ 0) :
    Minor.HasCertificate K := by
  let u (x : ℝ) (i : Fin 6) := if i = m then x else t i
  have cu : Continuous u := continuous_pi fun i => by
    by_cases h : i = m
    · simp only [u,h,ite_true]; exact continuous_id
    · simpa only [u,h,ite_false] using (continuous_const : Continuous (fun _ : ℝ => t i))
  have ub : u (t m) = t := by funext i; by_cases e : i = m <;> simp [u,e]
  have order : ∀ᶠ x in 𝓝 (t m), StrictMono (u x) ∧ u x 5 < u x 0 + 1 := by
    have lim : Tendsto u (𝓝 (t m)) (𝓝 t) := by
      simpa only [ub] using (cu.continuousAt (x := t m)).tendsto
    exact lim.eventually (Realization.stable_times ord width)
  let W (x : ℝ) (i : Fin 6) := K.curve (u x i) + z i • n
  have cw : Continuous W := continuous_pi fun i =>
    (K.continuous.comp ((continuous_apply i).comp cu)).add continuous_const
  have tre : ∀ᶠ x in 𝓝 (t m), Minor.Certified (W x) := by
    have init : Minor.Certified (W (t m)) := by simpa only [W,ub] using base
    exact cw.continuousAt.eventually init.stable
  let c (x : ℝ) := - F (K.curve x) / z m
  have cont : Continuous c := by
    have cf : Continuous F := F.continuous_of_finiteDimensional
    exact (cf.comp K.continuous).neg.div_const _
  have zero : c (t m) = 0 := by simp [c,at_m]
  let h (x : ℝ) (i : Fin 6) := F (K.curve (u x i)) + c x * z i
  have signs : ∀ᶠ x in 𝓝 (t m), ∀ i, F (K.curve (t i)) ≠ 0 →
      0 < F (K.curve (t i)) * h x i := by
    refine eventually_all.mpr fun i => ?_
    by_cases nz : F (K.curve (t i)) ≠ 0
    · have cf : Continuous F := F.continuous_of_finiteDimensional
      have ch : Continuous (fun x => F (K.curve (t i)) * h x i) :=
        continuous_const.mul ((cf.comp (K.continuous.comp ((continuous_apply i).comp cu))).add
          (cont.mul continuous_const))
      have hpos : 0 < F (K.curve (t i)) * h (t m) i := by
        simpa only [h,ub,zero,zero_mul,add_zero,sq] using sq_pos_of_ne_zero nz
      exact (continuousAt_const.eventually_lt ch.continuousAt hpos).mono (fun _ hx _ => hx)
    · exact Eventually.of_forall fun _ he => (nz he).elim
  obtain ⟨x,⟨hx,ne⟩,⟨ord',width'⟩,lift,sg⟩ :=
    (movable.and_eventually (order.and (tre.and signs))).exists
  have hp (i) : H (K.curve (u x i)) = a := by
    by_cases e : i = m <;> simp [u,e,hx,plane]
  have active (i) (hi : h x i ≠ 0) : i ≠ m := by
    intro e
    subst i
    apply hi
    simp only [h,u,ite_true,c]
    rw [div_mul_cancel₀ _ nonzero, add_neg_cancel]
  apply Realization.realize_lift K (u x) ord' width' H a n hn hp (h x)
  · intro i hi
    have im := active i hi
    have ni : F (K.curve (t i)) ≠ 0 := by
      intro e
      apply hi
      simp only [h,u,ite_eq_right im,e,fixed i im e,mul_zero,add_zero]
    rw [show u x i = t i from ite_eq_right im]
    exact (sides i ni).mono (fun _ hs => sign_trans hs (sg i ni))
  · obtain ⟨E,e⟩ := change_height (a := a) F hf hn
      (show c x ≠ 0 from div_ne_zero (neg_ne_zero.mpr ne) nonzero)
    have eq : E ∘ W x = fun i => K.curve (u x i) + h x i • n := by
      funext i
      exact e _ (hp i) (z i)
    rw [← eq]
    exact lift.affine E

namespace Record
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

/-- The line determined by two vertices, written in coordinates based at i. -/
def Axis (i j : Fin 6) := Submodule.span ℝ {R.P j - R.P i}

theorem axis_of_not_transverse {i j k : Fin 6} (ij : i ≠ j)
    (fail : ¬ Transverse R.P R.n i j k) : R.P k - R.P i ∈ R.Axis i j :=
  axis_of_failure R.injective R.unit R.plane ij fail

/-- On the record plane the zeros of F form precisely the line through i,j. -/
theorem axis_iff {i j u : Fin 6} (ij : i ≠ j)
    (F : Space →ᵃ[ℝ] ℝ) (fi : F (R.P i) = 0) (fj : F (R.P j) = 0) (fu : F (R.P u) ≠ 0)
    {P : Space} (hp : R.H P = R.a) : P - R.P i ∈ R.Axis i j ↔ F P = 0 := by
  have eval (X) : F.linear (X - R.P i) = F X := by
    simpa only [vsub_eq_sub,fi,sub_zero] using F.linear_apply_vsub X (R.P i)
  constructor
  · intro mem
    rw [← eval]
    exact (Submodule.span_singleton_le_iff_mem _ F.linear.ker).mpr
      ((eval (R.P j)).trans fj) mem
  · intro e
    have nh : R.H ≠ 0 := fun eq => R.unit.trans_ne one_ne_zero (by rw [eq]; rfl)
    exact Arc.lateral_zero (X := F.linear) (t := R.P u - R.P i) nh (by simp [R.plane])
      (sub_ne_zero.mpr (R.injective.ne ij.symm)) ((eval _).trans fj)
      (by simp [R.plane]) ((eval _).trans_ne fu) (by simp [hp,R.plane]) ((eval _).trans e)

/-- Choose a genuine lift and a vertical-invariant functional representing
the signed dependence. The lift needs extra heights only at k,y,z. -/
theorem planar_completion (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0)
    (fail : ¬ Transverse R.P R.n i j k) :
    ∃ (F : Space →ᵃ[ℝ] ℝ) (g : Fin 6 → ℝ), F.linear R.n = 0 ∧
      (∀ r, F (R.P r) = D.height r) ∧ g k ≠ 0 ∧
      (∀ r, r ≠ k → D.height r = 0 → g r = 0) ∧
      (∀ X, R.H X = R.a → (X - R.P i ∈ R.Axis i j ↔ F X = 0)) ∧
      Minor.Certified (fun r => K.curve (R.t r) + g (cyclicIndex r) • R.n) := by
  have nu (r) (h : D.height r = 0) : r ≠ u := by rintro rfl; exact D.ne_u h
  have ny (r) (h : D.height r = 0) : r ≠ y := by rintro rfl; exact D.ne_v h
  have nz (r) (h : D.height r = 0) : r ≠ z := by rintro rfl; exact D.ne_w h
  have span := R.spanExchange hb hd sec rank i j k u ij ik (nu i hi) jk (nu j hj) (nu k hk) fail
  obtain ⟨_,_,dep⟩ := choose_signs sec.ordered (ny k hk) (nz k hk) D.vw (fun _ => 0)
  let B := Classical.choice dep
  have off (r) (rk : r ≠ k) (h : D.height r = 0) : B.height r = 0 :=
    B.support r rk (ny r h) (nz r h)
  have bi := off i ik hi
  have bj := off j jk hj
  have bu := B.support u (nu k hk).symm D.uv D.uw
  obtain ⟨e,he⟩ := of_kernel hb hd B.kernel R.f R.n R.projection bi bj bu B.ne_u span
    (span.inPlane R.unit R.plane k)
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd D.kernel
  let F := a.comp e.symm.toAffineMap
  have eq (r) : F (R.P r + B.height r • R.n) = D.height r := by
    rw [← he]
    change a (e.symm (e _)) = _
    rw [e.symm_apply_apply,ha]
  have fi : F (R.P i) = 0 := by simpa only [bi,hi,zero_smul,add_zero] using eq i
  have fj : F (R.P j) = 0 := by simpa only [bj,hj,zero_smul,add_zero] using eq j
  have fu : F (R.P u) ≠ 0 := by
    have v := eq u
    rw [bu,zero_smul,add_zero] at v
    exact v.symm ▸ D.ne_u
  have axis (X) (h : R.H X = R.a) := R.axis_iff ij F fi fj fu h
  have fk := (axis _ (R.plane k)).mp (R.axis_of_not_transverse ij fail)
  have fn : F.linear R.n = 0 := by
    have v := eq k
    rw [affine_add,fk,zero_add,hk] at v
    exact (mul_eq_zero.mp v).resolve_left B.ne_u
  have values (r) : F (R.P r) = D.height r := by
    simpa only [affine_add,fn,mul_zero,add_zero] using eq r
  refine ⟨F,B.height,fn,values,B.ne_u,off,axis,?_⟩
  unfold ModelCertificate at model
  simpa only [Function.comp_def,he,R.at_time] using model.affine e

/-- A single planar escape from the fixed line suffices, including
arbitrarily recurrent departures and returns. -/
theorem of_planar_escape (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    {i j : Fin 6} (m : Fin 6) (ij : i ≠ j) (ik : i ≠ cyclicIndex m) (jk : j ≠ cyclicIndex m)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height (cyclicIndex m) = 0)
    (fail : ¬ Transverse R.P R.n i j (cyclicIndex m))
    (move : ∃ᶠ x in 𝓝 (R.t m), R.H (K.curve x) = R.a ∧ K.curve x - R.P i ∉ R.Axis i j) :
    Minor.HasCertificate K := by
  obtain ⟨F,g,fn,val,nonzero,off,axis,base⟩ :=
    R.planar_completion model hb hd sec rank D ij ik jk hi hj hk fail
  have he (r) : F (K.curve (R.t r)) = D.height (cyclicIndex r) := by
    rw [← R.at_time,val]
  refine move_in_plane K R.t R.ord R.width R.H R.a R.n R.unit
    (fun r => by rw [← R.at_time]; exact R.plane _) F fn (g ∘ cyclicIndex) base m
    nonzero ((he m).trans hk) ?_ ?_ ?_
  · intro r ne eq
    exact off _ (cyclicIndex_bijective.1.ne ne) ((he r).symm.trans eq)
  · intro r ne
    rw [he] at ne ⊢
    obtain ⟨c,hc,e⟩ := D.same_sign _ ne
    apply (sides _ ne r rfl).mono
    intro x hx
    rw [e,mul_left_comm]
    exact mul_pos hc hx
  · exact move.mono (fun x h => ⟨h.1,fun f => h.2 ((axis _ h.1).mpr f)⟩)
end Record

end
end Tame.Lift
end

/-! ## Tame.StraightFixed -/
section

/-!
# Straight neighborhoods at the fixed vertices

Under a signed dependence, an off-plane departure at a fixed vertex
and a planar motion away from the fixed line each give a trefoil.
Consequently every remaining fixed contact has a full parameter
neighborhood mapping into the line through either of the other two.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section

variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

/-- A fourth sign can be used even if the initial sign assignment takes
value zero at every point outside the active triple. -/
theorem of_fourth (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    {k : Fin 6} (hk : D.height k = 0) {s : ℝ} (hs : s ≠ 0) (fourth : R.Offers k s) :
    Minor.HasCertificate K := by
  have uk : u ≠ k := by rintro rfl; exact D.ne_u hk
  have yk : y ≠ k := by rintro rfl; exact D.ne_v hk
  have zk : z ≠ k := by rintro rfl; exact D.ne_w hk
  let a (r : Fin 6) := if r = k then s else sg r
  let d' : Dependence (changed p b d v w) a u y z :=
    ⟨D.uv,D.uw,D.vw,D.a,D.b,D.c,D.pa,D.pb,D.pc,
     by simpa only [a,if_neg uk] using D.su,by simpa only [a,if_neg yk] using D.sv,
     by simpa only [a,if_neg zk] using D.sw,
     by simpa only [a,if_neg uk,if_neg yk,if_neg zk] using D.relation⟩
  exact R.four_of_exchange model hb hd sec (R.spanExchange hb hd sec rank) d' uk yk zk
    (by simpa [a] using hs) (by simpa [a,uk] using sides u D.ne_u)
    (by simpa [a,yk] using sides y D.ne_v) (by simpa [a,zk] using sides z D.ne_w)
    (by simpa [a] using fourth)

theorem planar_near_fixed (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    (no : ¬ Minor.HasCertificate K) (m : Fin 6) (hk : D.height (cyclicIndex m) = 0) :
    ∀ᶠ x in 𝓝 (R.t m), R.H (K.curve x) = R.a := by
  have noSign (s : ℝ) (hs : s ≠ 0) : ¬ R.Occurs m s := by
    intro h
    apply no
    apply R.of_fourth model hb hd sec rank D sides hk hs
    intro r e
    exact cyclicIndex_bijective.1 e ▸ h
  have above := not_frequently.mp (noSign 1 one_ne_zero)
  have below := not_frequently.mp (noSign (-1) (by norm_num))
  filter_upwards [above,below] with x a b
  simp only [mul_one,mul_neg_one,not_lt] at a b
  linarith

theorem fixed_collinear (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) (no : ¬ Minor.HasCertificate K)
    {i j k : Fin 6} (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0) :
    ¬ Transverse R.P R.n i j k := by
  intro span
  apply no
  refine R.realize model hb hd D.kernel ?_ hi hj hk D.ne_u span
  intro r ne
  obtain ⟨c,hc,e⟩ := D.same_sign _ ne
  apply (sides _ ne r rfl).mono
  intro s hs
  rw [e,mul_left_comm]
  exact mul_pos hc hs

/-- When no intrexagon exists, every fixed vertex is interior to a straight
interval on the line joining the other two. The eventual assertion is over
all nearby parameters, including ones outside the original plane section. -/
theorem straight_near_fixed (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) (no : ¬ Minor.HasCertificate K)
    {i j : Fin 6} (m : Fin 6) (ij : i ≠ j) (ik : i ≠ cyclicIndex m) (jk : j ≠ cyclicIndex m)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height (cyclicIndex m) = 0) :
    ∀ᶠ x in 𝓝 (R.t m), K.curve x - R.P i ∈ R.Axis i j := by
  have fail := R.fixed_collinear model hb hd D sides no hi hj hk
  by_contra h
  have off := not_eventually.mp h
  have flat := R.planar_near_fixed model hb hd sec rank D sides no m hk
  apply no
  apply R.of_planar_escape model hb hd sec rank D sides m ij ik jk hi hj hk fail
  exact (off.and_eventually flat).mono fun _ h => h.symm

end
end Tame.Lift.Record
end

/-! ## Tame.Slide -/
section

/-!
# Maximal motion along straight intervals

The parameter q measures travel along one line at specified signed rates.
We maximize q over weakly ordered parameter tuples, fixing every stationary
vertex and keeping each moving vertex in its original component of the line
section. Compactness gives a maximizer. If no collision occurs, local
injectivity of the knot and the intermediate value theorem imply that some
moving vertex has reached a point without a straight neighborhood.
-/

namespace Tame.Slide
open Set Filter Topology
noncomputable section
variable {K : Knot} {t c : Fin 6 → ℝ} {v : Space} {L : Set Space}

theorem closed_component (hl : IsClosed L) {P : Space} (hp : P ∈ L) :
    IsClosed (connectedComponentIn L P) := by
  rw [connectedComponentIn_eq_image hp]
  exact hl.isClosedMap_subtype_val _ isClosed_connectedComponent

/-- A local straight subarc covers a relative neighborhood of its point on
the line, and the entire small motion stays in the same line component. -/
theorem straight_arc (K : Knot) {t : ℝ} (nv : v ≠ 0)
    (near : ∀ᶠ s in 𝓝 t, K.curve s ∈ L ∧
      K.curve s - K.curve t ∈ Submodule.span ℝ {v}) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 (0 : ℝ), ∃ s, dist s t < ε ∧ K.curve s = K.curve t + y • v ∧
      K.curve s ∈ connectedComponentIn L (K.curve t) := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  obtain ⟨δ,hδ,valid⟩ := Metric.eventually_nhds_iff.mp near
  let r := min (min ε δ) 1 / 4
  have hr : 0 < r := by unfold r; positivity
  have re : r < ε := by
    unfold r; linarith [min_le_left (min ε δ) (1:ℝ),min_le_left ε δ]
  have rd : r < δ := by
    unfold r; linarith [min_le_left (min ε δ) (1:ℝ),min_le_right ε δ]
  have r1 : r+r < 1 := by unfold r; linarith [min_le_right (min ε δ) (1:ℝ)]
  let I := Icc (t-r) (t+r)
  have hab : t-r ≤ t+r := by linarith
  have ht : t ∈ I := ⟨by linarith,by linarith⟩
  have close (s) (hs : s ∈ I) : dist s t ≤ r := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let f (s) := g (K.curve s - K.curve t)
  have cf : Continuous f := g.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  have chart (s) (hs : s ∈ I) : K.curve s = K.curve t + f s • v := by
    obtain ⟨y,e⟩ := Submodule.mem_span_singleton.mp (valid ((close s hs).trans_lt rd)).2
    have fy : f s = y := by simp only [f,← e,map_smul,hg,smul_eq_mul,mul_one]
    rw [fy,e]
    abel
  have inj : InjOn f I := by
    intro s hs p hp eq
    have e := (chart s hs).trans (by rw [eq,← chart p hp])
    rcases lt_trichotomy s p with h|h|h
    · exact (Ray.knot_distinct K h (by linarith [hs.1,hp.2]) e).elim
    · exact h
    · exact (Ray.knot_distinct K h (by linarith [hp.1,hs.2]) e.symm).elim
  have covered : f '' I ∈ 𝓝 (0:ℝ) := by
    rw [← show f t = 0 by simp [f]]
    rcases cf.continuousOn.strictMonoOn_of_injOn_Icc' hab inj with inc|dec
    · exact mem_of_superset
        (Icc_mem_nhds (inc (left_mem_Icc.mpr hab) ht (by linarith))
          (inc ht (right_mem_Icc.mpr hab) (by linarith)))
        (intermediate_value_Icc hab cf.continuousOn)
    · exact mem_of_superset
        (Icc_mem_nhds (dec ht (right_mem_Icc.mpr hab) (by linarith))
          (dec (left_mem_Icc.mpr hab) ht (by linarith)))
        (intermediate_value_Icc' hab cf.continuousOn)
  have same : K.curve '' I ⊆ connectedComponentIn L (K.curve t) := by
    apply (isPreconnected_Icc.image _ K.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ht)
    rintro _ ⟨s,hs,rfl⟩
    exact (valid ((close s hs).trans_lt rd)).1
  filter_upwards [covered] with y hy
  obtain ⟨s,hs,rfl⟩ := hy
  exact ⟨s,(close s hs).trans_lt re,chart s hs,same (mem_image_of_mem _ hs)⟩

structure State (K : Knot) (t c : Fin 6 → ℝ) (v : Space) (L : Set Space)
    (x : Fin 6 → ℝ) (q : ℝ) : Prop where
  forward : 0 ≤ q
  order : Monotone x
  width : x 5 ≤ x 0 + 1
  anchor : ∀ i, c i = 0 → x i = t i
  point : ∀ i, K.curve (x i) = K.curve (t i) + (q*c i) • v
  contact : ∀ i, c i ≠ 0 → K.curve (x i) ∈ connectedComponentIn L (K.curve (t i))

theorem State.initial (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (inL : ∀ i, c i ≠ 0 → K.curve (t i) ∈ L) : State K t c v L t 0 :=
  ⟨le_rfl,ord.monotone,width.le,fun _ _ => rfl,fun _ => by simp,
    fun i h => mem_connectedComponentIn (inL i h)⟩

theorem closed_state (hl : IsClosed L) (inL : ∀ i, c i ≠ 0 → K.curve (t i) ∈ L)
    {q : (Fin 6 → ℝ) → ℝ} (cq : Continuous q) :
    IsClosed {x | State K t c v L x (q x)} := by
  have eq : {x | State K t c v L x (q x)} =
      {x | 0 ≤ q x} ∩ (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x i ≤ x j}) ∩
      {x | x 5 ≤ x 0 + 1} ∩ (⋂ i, ⋂ (_ : c i = 0), {x | x i = t i}) ∩
      (⋂ i, {x | K.curve (x i) = K.curve (t i) + (q x * c i) • v}) ∩
      (⋂ i, ⋂ (_ : c i ≠ 0), {x | K.curve (x i) ∈ connectedComponentIn L (K.curve (t i))}) := by
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,mem_iInter]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.forward,fun _ _ e => h.order e⟩,h.width⟩,h.anchor⟩,h.point⟩,h.contact⟩
    · rintro ⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩
      exact ⟨a,fun _ _ => b _ _,d,e,f,g⟩
  rw [eq]
  have ct (i : Fin 6) : Continuous (fun x : Fin 6 → ℝ => K.curve (x i)) :=
    K.continuous.comp (continuous_apply i)
  refine (((((isClosed_le continuous_const cq).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_le (continuous_apply _) ((continuous_apply _).add continuous_const)
  · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  · exact isClosed_iInter fun i =>
      isClosed_eq (ct i) (continuous_const.add ((cq.mul continuous_const).smul continuous_const))
  · exact isClosed_iInter fun i => isClosed_iInter fun h =>
      (closed_component hl (inL i h)).preimage (ct i)

theorem maximum (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (nv : v ≠ 0) (hl : IsClosed L) (inL : ∀ i, c i ≠ 0 → K.curve (t i) ∈ L)
    {a b : Fin 6} (fixed : c a = 0) (moving : c b ≠ 0) :
    ∃ x q, State K t c v L x q ∧ ∀ y r, State K t c v L y r → r ≤ q := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  let q (x : Fin 6 → ℝ) := g (K.curve (x b) - K.curve (t b)) / c b
  have cq : Continuous q := (g.continuous_of_finiteDimensional.comp
    ((K.continuous.comp (continuous_apply b)).sub continuous_const)).div_const _
  have recover (x r) (s : State K t c v L x r) : q x = r := by
    unfold q
    rw [s.point b,add_sub_cancel_left,map_smul,smul_eq_mul,hg,mul_one,mul_div_cancel_right₀ _ moving]
  let box := Icc (fun _ : Fin 6 => t a - 1) (fun _ => t a + 1)
  have bound (x r) (s : State K t c v L x r) : x ∈ box := by
    have h0 (i : Fin 6) := s.order (Fin.zero_le i)
    have h5 (i : Fin 6) := s.order (show i ≤ 5 from Fin.le_last i)
    constructor <;> intro i <;> dsimp <;> linarith [s.anchor a fixed,s.width,h0 i,h5 i,h0 a,h5 a]
  have compact : IsCompact (box ∩ {x | State K t c v L x (q x)}) :=
    isCompact_Icc.inter_right (closed_state hl inL cq)
  have init : State K t c v L t 0 := State.initial ord width inL
  have nonempty : (box ∩ {x | State K t c v L x (q x)}).Nonempty :=
    ⟨t,bound t 0 init,show State K t c v L t (q t) by rw [recover t 0 init]; exact init⟩
  obtain ⟨x,hx,maxq⟩ := compact.exists_isMaxOn nonempty cq.continuousOn
  refine ⟨x,q x,hx.2,?_⟩
  intro y r s
  have eq := recover y r s
  have sy : State K t c v L y (q y) := by rw [eq]; exact s
  exact eq ▸ (show q y ≤ q x from maxq ⟨bound y r s,sy⟩)

variable {x : Fin 6 → ℝ} {q : ℝ}

theorem State.strict (s : State K t c v L x q) (inj : Function.Injective (K.curve ∘ x)) :
    StrictMono x ∧ x 5 < x 0 + 1 := by
  refine ⟨s.order.strictMono_of_injective (fun _ _ h => inj (congrArg K.curve h)),
    lt_of_le_of_ne s.width ?_⟩
  intro eq
  apply (show (5 : Fin 6) ≠ 0 by decide)
  apply inj
  change K.curve (x 5) = K.curve (x 0)
  rw [eq,K.periodic]

theorem State.advance (s : State K t c v L x q) (ord : StrictMono x)
    (width : x 5 < x 0 + 1) (nv : v ≠ 0)
    (near : ∀ i, c i ≠ 0 → ∀ᶠ a in 𝓝 (x i), K.curve a ∈ L ∧
      K.curve a - K.curve (x i) ∈ Submodule.span ℝ {v}) :
    ∃ y r, q < r ∧ State K t c v L y r := by
  obtain ⟨ε,he,stable⟩ := Metric.eventually_nhds_iff.mp (Realization.stable_times ord width)
  have ev : ∀ᶠ r in 𝓝 q, ∀ i, ∃ a, dist a (x i) < ε ∧ (c i = 0 → a = t i) ∧
      K.curve a = K.curve (t i) + (r*c i) • v ∧
      (c i ≠ 0 → K.curve a ∈ connectedComponentIn L (K.curve (t i))) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : c i = 0
    · exact Eventually.of_forall fun r =>
        ⟨x i,by simpa using he,s.anchor i,by simp [s.anchor i h,h],fun hn => (hn h).elim⟩
    have lim : Tendsto (fun r => (r-q)*c i) (𝓝 q) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℝ) (x := 𝓝 q)).sub_const q).mul_const (c i)
    filter_upwards [lim.eventually (straight_arc K nv (near i h) he)] with r hr
    obtain ⟨a,ha,eq,hmem⟩ := hr
    refine ⟨a,ha,fun hz => (h hz).elim,?_,fun _ => ?_⟩
    · rw [eq,s.point]; module
    · rw [connectedComponentIn_eq (s.contact i h)]; exact hmem
  obtain ⟨r,hr,all⟩ := ev.exists_gt
  choose y hy using all
  have close : dist y x < ε := (dist_pi_lt_iff he).mpr fun i => (hy i).1
  obtain ⟨ord',width'⟩ := stable close
  exact ⟨y,r,hr,s.forward.trans hr.le,ord'.monotone,width'.le,
    fun i => (hy i).2.1,fun i => (hy i).2.2.1,fun i => (hy i).2.2.2⟩

end
end Tame.Slide

namespace Tame.Lift.Record
open Model Set
noncomputable section
variable {K : Knot} {p : ℝ} {v w : Point} (R : Record K p v w)

def lineSection (i j : Fin 6) := {X : Space | X ∈ range K.curve ∧ X - R.P i ∈ R.Axis i j}

theorem closed_lineSection (i j : Fin 6) : IsClosed (R.lineSection i j) :=
  (Ray.knot_compact K).isClosed.inter
    ((R.Axis i j).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))

/-- Three distinct records may not share a single component of a straight
line section of the knot. -/
def NoTriple : Prop := ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
  R.P k - R.P i ∈ R.Axis i j →
  ¬ (connectedComponentIn (R.lineSection i j) (R.P i) =
       connectedComponentIn (R.lineSection i j) (R.P j) ∧
     connectedComponentIn (R.lineSection i j) (R.P i) =
       connectedComponentIn (R.lineSection i j) (R.P k))

end
end Tame.Lift.Record
end

/-! ## Tame.TripleLimit -/
section

/-!
# Straight components under perturbation

A connected set in a line contains the full segment between any two of
its points. Hence the three points of a common straight contact component
would force all three joining segments to lie in the knot. That condition
is closed even if some labels coincide in the limit. This gives a uniform
neighborhood of the limiting configurations on which NoTriple holds.
-/

namespace Tame
open Set Filter Topology
noncomputable section
variable {K : Knot}

theorem segment_of_line_component {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (conn : IsPreconnected C)
    {P V : E} (nv : V ≠ 0)
    (axis : ∀ X ∈ C, X - P ∈ Submodule.span ℝ {V})
    {X Y : E} (hx : X ∈ C) (hy : Y ∈ C) : segment ℝ X Y ⊆ C := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  let f (Z : E) := g (Z - P)
  have cf : Continuous f := g.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  let l := AffineMap.lineMap (k:=ℝ) P (V + P)
  have chart (Z) (hz : Z ∈ C) : l (f Z) = Z := by
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp (axis Z hz)
    have eq : f Z = r := by simp only [f,← e,map_smul,hg,smul_eq_mul,mul_one]
    rw [eq,AffineMap.lineMap_apply_module',add_sub_cancel_right,e,sub_add_cancel]
  rw [← chart X hx,← chart Y hy,← image_segment]
  rintro _ ⟨r,h,rfl⟩
  obtain ⟨Z,z,rfl⟩ := (conn.image f cf.continuousOn).convex.segment_subset
    (mem_image_of_mem f hx) (mem_image_of_mem f hy) h
  rwa [chart Z z]

/-- In every triple some pair fails to span a segment entirely in K.
The limiting positions need not be distinct. -/
def SeparatedTriples (K : Knot) (P : Fin 6 → Space) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    ¬ (segment ℝ (P i) (P j) ⊆ range K.curve ∧
       segment ℝ (P i) (P k) ⊆ range K.curve ∧
       segment ℝ (P j) (P k) ⊆ range K.curve)

theorem isClosed_segment_in_knot (K : Knot) (i j : Fin 6) :
    IsClosed {P : Fin 6 → Space | segment ℝ (P i) (P j) ⊆ range K.curve} := by
  have eq : {P : Fin 6 → Space | segment ℝ (P i) (P j) ⊆ range K.curve} =
      ⋂ r : Icc (0 : ℝ) 1, {P | P i + r.val • (P j - P i) ∈ range K.curve} := by
    ext P
    simp only [mem_setOf_eq,mem_iInter,segment_eq_image']
    constructor
    · exact fun h r => h ⟨r,r.property,rfl⟩
    · rintro h _ ⟨r,hr,rfl⟩
      exact h ⟨r,hr⟩
  rw [eq]
  exact isClosed_iInter fun r => (Ray.knot_compact K).isClosed.preimage
    ((continuous_apply i).add (((continuous_apply j).sub (continuous_apply i)).const_smul r.val))

theorem isOpen_separatedTriples (K : Knot) : IsOpen {P | SeparatedTriples K P} := by
  apply isOpen_iff_mem_nhds.mpr
  intro P hp
  change ∀ᶠ Q in 𝓝 P, SeparatedTriples K Q
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have cl := (isClosed_segment_in_knot K i j).inter
      ((isClosed_segment_in_knot K i k).inter (isClosed_segment_in_knot K j k))
    have ev := cl.isOpen_compl.eventually_mem (x := P) (hp i j k h.1 h.2.1 h.2.2)
    exact ev.mono fun _ hn _ _ _ => hn
  · exact Eventually.of_forall fun _ ij ik jk => (h ⟨ij,ik,jk⟩).elim

namespace Lift.Record
open Model
variable {p : ℝ} {v w : Point} (R : Record K p v w)

theorem noTriple_of_separated (sep : SeparatedTriples K R.P) : R.NoTriple := by
  rintro i j k ij ik jk onAxis ⟨eij,eik⟩
  let L := R.lineSection i j
  let C := connectedComponentIn L (R.P i)
  have inc : C ⊆ L := connectedComponentIn_subset _ _
  have points (r) : R.P r ∈ range K.curve := by
    obtain ⟨m,rfl⟩ := cyclicIndex_bijective.2 r
    exact ⟨R.t m,(R.at_time m).symm⟩
  have hi : R.P i ∈ C := mem_connectedComponentIn ⟨points i,by simp⟩
  have hj : R.P j ∈ C := by
    unfold C L
    rw [eij]
    exact mem_connectedComponentIn ⟨points j,Submodule.subset_span (by simp)⟩
  have hk : R.P k ∈ C := by
    unfold C L
    rw [eik]
    exact mem_connectedComponentIn ⟨points k,onAxis⟩
  have nv : R.P j - R.P i ≠ 0 := sub_ne_zero.mpr (R.injective.ne ij.symm)
  have seg {X Y} (hx : X ∈ C) (hy : Y ∈ C) : segment ℝ X Y ⊆ range K.curve :=
    (segment_of_line_component isPreconnected_connectedComponentIn (P := R.P i) nv
      (fun _ h => (inc h).2) hx hy).trans fun _ h => (inc h).1
  exact sep i j k ij ik jk ⟨seg hi hj,seg hi hk,seg hj hk⟩

end Lift.Record

end
end Tame
end

/-! ## Tame.StraightSeparation -/
section

/-!
# Four separated contacts

Cyclic order forbids the two outer chords. Positive distance progress
forbids all chords across the base station. No hypothesis about the
number of components of the line section is used.
-/
namespace Tame.Ray
open Set
noncomputable section
variable {K : Knot} {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

theorem no_interleaved_chord {x a y b : ℝ}
    (xa : x < a) (ay : a < y) (yb : y < b) (bx : b < x+1)
    (badA : ¬ segment ℝ (K.curve x) (K.curve a) ⊆ range K.curve)
    (badB : ¬ segment ℝ (K.curve x) (K.curve b) ⊆ range K.curve) :
    ¬ segment ℝ (K.curve x) (K.curve y) ⊆ range K.curve := by
  intro seg
  rcases chord_gap K xa ay yb bx seg with h|h
  · exact badA (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h).trans seg)
  · exact badB (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h).trans seg)

/-- Every nonpositive station is separated from both progressing hits. -/
theorem Straight.barriers (q : Straight K z a b r s) {x : ℝ} {X : Space}
    (hx : x ≤ 0) (atX : secant K z x = X) :
    (¬ segment ℝ X (travel K (z,a)) ⊆ range K.curve) ∧
    (¬ segment ℝ X (travel K (z,b)) ⊆ range K.curve) := by
  rw [← atX,← q.redHit,← q.blueHit]
  exact ⟨barrier K q.positive q.redProgress hx, barrier K q.positive q.blueProgress hx⟩

theorem Straight.front_barriers (q : Straight K z a b r s) :
    (¬ segment ℝ (first K z) (travel K (z,a)) ⊆ range K.curve) ∧
    (¬ segment ℝ (first K z) (travel K (z,b)) ⊆ range K.curve) :=
  q.barriers (neg_nonpos.mpr (norm_nonneg _)) (secant_first K q.positive z)

theorem Straight.rear_barriers (q : Straight K z a b r s) :
    (¬ segment ℝ (second K z) (travel K (z,a)) ⊆ range K.curve) ∧
    (¬ segment ℝ (second K z) (travel K (z,b)) ⊆ range K.curve) :=
  q.barriers le_rfl (secant_zero K z)

theorem Straight.base_gap (q : Straight K z a b r s) :
    ¬ segment ℝ (first K z) (second K z) ⊆ range K.curve := by
  exact no_interleaved_chord (K := K) (x := z.1.val) (a := z.1.val + a.val)
    (y := z.1.val + z.2.val) (b := z.1.val + b.val)
    (lt_add_of_pos_right _ q.firstGap) (by gcongr; exact q.secondGap)
    (by gcongr; exact q.thirdGap) (by gcongr; exact q.fourthGap)
    q.front_barriers.1 q.front_barriers.2

theorem Straight.hit_gap (q : Straight K z a b r s) :
    ¬ segment ℝ (travel K (z,a)) (travel K (z,b)) ⊆ range K.curve := by
  refine no_interleaved_chord (K := K) (x := z.1.val + a.val) (a := z.1.val + z.2.val)
    (y := z.1.val + b.val) (b := z.1.val + 1)
    (by gcongr; exact q.secondGap) (by gcongr; exact q.thirdGap) (by gcongr; exact q.fourthGap)
    (add_lt_add_left (lt_add_of_pos_right _ q.firstGap) 1) ?_ ?_
  · rw [segment_symm]; exact q.rear_barriers.1
  · rw [K.periodic,segment_symm]; exact q.front_barriers.1

end
end Tame.Ray
end

/-! ## Tame.SplitLimit -/
section

/-!
# Long gaps in a limiting straight record

A zero distance integral need not shrink the parameter gap. It puts
the entire arc on the limiting line. This suffices both for the cyclic
order of the hits and for the orientation of the changed ray.
-/

namespace Tame.Ray
open Set
noncomputable section

def increase (K : Knot) (l : LineParam) (a h : ℝ) :=
  lineCoordinate K.curve (through K l) (a+h) - lineCoordinate K.curve (through K l) a

variable {K : Knot} {l : LineParam} {t h : ℝ}

theorem arc_of_zero (pos : 0 < h) (zero : increase K l t h = 0) :
    ∀ x ∈ Icc t (t+h), K.curve x ∈ through K l :=
  ((lineCoordinate_properties K.continuous (axisLine_closed _ _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))).2.2.2 _ _
    (lt_add_of_pos_right _ pos)).mp (sub_eq_zero.mp zero).symm

/-- With zero line growth the arc itself is convex. This also covers a
collapsed time interval. -/
theorem convex_of_zero (pos : 0 ≤ h) (zero : increase K l t h = 0) :
    Convex ℝ (K.curve '' Icc t (t+h)) := by
  rcases pos.eq_or_lt with e|p
  · subst h
    rw [add_zero,Icc_self,image_singleton]
    exact convex_singleton _
  have conn := isPreconnected_Icc.image K.curve
    (K.continuous.continuousOn (s := Icc t (t+h)))
  have nv : l.2.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  refine convex_iff_segment_subset.mpr fun _ hx _ hy =>
    segment_of_line_component conn (P := K.curve l.1) nv ?_ hx hy
  rintro _ ⟨u,hu,rfl⟩
  exact arc_of_zero p zero u hu

theorem segment_of_zero (pos : 0 < h) (zero : increase K l t h = 0)
    {x : ℝ} (hx : x ∈ Icc t (t+h)) :
    segment ℝ (K.curve t) (K.curve x) ⊆ range K.curve :=
  ((convex_of_zero pos.le zero).segment_subset (mem_image_of_mem _
    (left_mem_Icc.mpr (le_add_of_nonneg_right pos.le))) (mem_image_of_mem _ hx)).trans
    (image_subset_range _ _)

theorem short_of_segment_gap (zero : increase K l t h = 0)
    {v : ℝ} (pos : 0 < v)
    (gap : ¬segment ℝ (K.curve t) (K.curve (t+v)) ⊆ range K.curve) : h < v := by
  by_contra! h'
  exact gap (segment_of_zero (pos.trans_le h') zero
    ⟨le_add_of_nonneg_right pos.le,add_le_add_right h' t⟩)

variable {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

/-- The initial gap never reaches the red hit. The final gap never
reaches the blue hit, even when its supporting line is different. -/
theorem Straight.split_order (q : Straight K z a b r s) {h k : ℝ}
    (zeroA : increase K l z.1 h = 0)
    (zeroW : increase K l (z.1.val + z.2.val) k = 0) :
    h < a.val ∧ z.2.val + k < b.val := by
  have sep₁ := q.front_barriers.1
  have sep₂ := q.rear_barriers.2
  change ¬segment ℝ (K.curve (z.1.val + z.2.val)) (K.curve (z.1.val + b.val)) ⊆ _ at sep₂
  rw [show z.1.val + b.val = (z.1.val + z.2.val) + (b.val - z.2.val) by ring] at sep₂
  exact ⟨short_of_segment_gap zeroA q.firstGap sep₁,
    by linarith [short_of_segment_gap zeroW (sub_pos.mpr q.thirdGap) sep₂]⟩

/-- The collinearity conclusion alone needs no record or hit assumptions. -/
theorem scalar_of_zero (K : Knot) (ht : 0 < τ) (z : Base τ) {h : Time}
    (onW : second K z ∈ through K l)
    (zero : increase K l z.1 h = 0) :
    ∃ c : ℝ, second K z - travel K (z,h) = c • (second K z - first K z) := by
  rcases h.property.1.eq_or_lt with e|p
  · refine ⟨1,?_⟩
    change second K z - K.curve (z.1.val + h.val) = _
    rw [← e,add_zero,one_smul]; rfl
  have all := arc_of_zero p zero
  have ha : first K z ∈ through K l := all _ ⟨le_rfl,by linarith⟩
  have hu : travel K (z,h) ∈ through K l := all _ ⟨by linarith,le_rfl⟩
  let M := Submodule.span ℝ {l.2.val}
  have hw : second K z - first K z ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem onW ha
  have hv : second K z - travel K (z,h) ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem onW hu
  obtain ⟨u,eu⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨v,ev⟩ := Submodule.mem_span_singleton.mp hv
  have ne : u ≠ 0 := fun h' => secant_nonzero K ht z (by rw [← eu,h',zero_smul])
  exact ⟨v/u,by rw [← eu,← ev,smul_smul,div_mul_cancel₀ _ ne]⟩

/-- The orientation is forced by the missing chord AW, including
when the first gap converges to an entire straight interval. -/
theorem Straight.positive_scalar (q : Straight K z a b r s) {h : Time}
    (onW : second K z ∈ through K l) (zero : increase K l z.1 h = 0) :
    ∃ c : ℝ, 0 < c ∧ second K z - travel K (z,h) = c • (second K z - first K z) := by
  obtain ⟨c,hc⟩ := scalar_of_zero K q.positive z onW zero
  refine ⟨c,?_,hc⟩
  by_contra! hn
  have pos : 0 < h.val := by
    rcases h.property.1.eq_or_lt with e|p
    · have eq : travel K (z,h) = first K z := by unfold travel; simp only [← e,add_zero]; rfl
      rw [eq] at hc
      have neu := secant_nonzero K q.positive z
      have h1 : c = 1 := (smul_left_injective ℝ neu) (by simpa using hc.symm)
      linarith
    exact p
  have seg : segment ℝ (first K z) (travel K (z,h)) ⊆ range K.curve :=
    segment_of_zero pos zero ⟨le_add_of_nonneg_right pos.le,le_rfl⟩
  apply q.base_gap
  apply Subset.trans _ seg
  refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
  have d : 1 ≤ 1-c := by linarith
  rw [segment_eq_image']
  refine ⟨(1-c)⁻¹,⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ d⟩,?_⟩
  have hu : travel K (z,h) - first K z = (1-c) • (second K z - first K z) := by
    rw [sub_smul,one_smul,← hc]; abel
  change first K z + _ • (travel K (z,h) - first K z) = second K z
  rw [hu,inv_smul_smul₀ (by linarith : 1-c ≠ 0)]
  abel

end
end Tame.Ray
end

/-! ## Tame.BoxGaps -/
section

/-!
# The two gap equations on the actual line WZ

The two coordinates of the box specify the forward parameter gaps from A
and W, respectively. Both increases are measured against the line WZ.
Wrapping the anchor parameter is discontinuous. Its use inside the
distance integral is continuous because the seam gives the same line.
-/
namespace Tame.Ray.Box
open Set Metric
noncomputable section

abbrev FrameBase (τ : ℝ) := Base τ × (Bool → Time)
variable (K : Knot) {τ δ : ℝ}

/-- False indexes the gap A to U, true the gap W to Z. -/
def start (p : FrameBase τ) (i : Bool) : ℝ :=
  if i then p.1.1.val + p.1.2.val else p.1.1.val

def gap (δ : ℝ) (p : FrameBase τ) (i : Bool) : ℝ :=
  δ + (1-2*δ)*(p.2 i).val

theorem start_continuous (i : Bool) : Continuous (fun p : FrameBase τ => start p i) := by
  cases i
  · exact continuous_fst.fst.subtype_val
  · exact continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val

theorem gap_continuous (δ : ℝ) (i : Bool) : Continuous (fun p : FrameBase τ => gap δ p i) :=
  continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_snd).subtype_val)

theorem start_mem (ht : 0 < τ) (p : FrameBase τ) (i : Bool) : start p i ∈ Icc (0:ℝ) 2 := by
  cases i <;> simp only [start,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith [p.1.1.property.1,p.1.1.property.2,p.1.2.property.1,p.1.2.property.2]

theorem gap_mem (hs : δ < 1/2) (p : FrameBase τ) (i : Bool) :
    gap δ p i ∈ Icc δ (1-δ) := by
  have width : 0 ≤ 1-2*δ := by linarith
  exact ⟨le_add_of_nonneg_right (mul_nonneg width (p.2 i).property.1),
    by unfold gap; linarith [mul_le_of_le_one_right width (p.2 i).property.2]⟩

theorem start_seam (d : Icc τ (1-τ)) (u : Bool → Time) (i : Bool) :
    start (topEdge d,u) i = start (bottom d,u) i + 1 := by
  cases i <;> simp [start,topEdge,bottom,add_comm]

def chord (δ : ℝ) (p : FrameBase τ) :=
  K.curve (start p true + gap δ p true) - K.curve (start p true)

theorem chord_continuous (δ : ℝ) : Continuous (chord K (τ := τ) δ) :=
  (K.continuous.comp ((start_continuous true).add (gap_continuous δ true))).sub
    (K.continuous.comp (start_continuous true))

theorem chord_ne (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) : chord K δ p ≠ 0 := by
  have h := gap_mem hs p true
  exact sub_ne_zero.mpr (knot_distinct K
    (show start p true < start p true + gap δ p true by linarith [h.1])
    (by linarith [h.2])).symm

def unitChord (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) : sphere (0 : Space) 1 :=
  ⟨‖chord K δ p‖⁻¹ • chord K δ p,by
    rw [mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (chord_ne K hd hs p))]⟩

theorem unitChord_continuous (hd : 0 < δ) (hs : δ < 1/2) :
    Continuous (unitChord K (τ := τ) hd hs) :=
  (((chord_continuous K δ).norm.inv₀ (fun p => norm_ne_zero_iff.mpr (chord_ne K hd hs p))).smul
    (chord_continuous K δ)).subtype_mk _

/-- The anchor is W and the unit vector points from W toward Z. -/
def wz (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) : LineParam :=
  (wrap (start p true),unitChord K hd hs p)

theorem wz_line (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) :
    through K (wz K hd hs p) = axisLine (K.curve (start p true)) (chord K δ p) := by
  change axisLine (K.curve (Int.fract (start p true))) (‖chord K δ p‖⁻¹ • chord K δ p) = _
  rw [knot_fract]
  unfold axisLine
  rw [Submodule.span_singleton_smul_eq (inv_ne_zero
    (norm_ne_zero_iff.mpr (chord_ne K hd hs p))).isUnit]

theorem wz_seam (hd : 0 < δ) (hs : δ < 1/2) (d : Icc τ (1-τ)) (u : Bool → Time) :
    wz K hd hs (topEdge d,u) = wz K hd hs (bottom d,u) := by
  have e : chord K δ (topEdge d,u) = chord K δ (bottom d,u) := by
    unfold chord
    rw [start_seam,add_right_comm _ (1 : ℝ),K.periodic,K.periodic]
    rfl
  apply Prod.ext
  · change wrap (start (topEdge d,u) true) = wrap (start (bottom d,u) true)
    rw [start_seam]
    simpa only [Int.cast_one] using wrap_add (start (bottom d,u) true) 1
  · exact Subtype.ext (congrArg (fun z : Space => ‖z‖⁻¹ • z) e)

theorem wz_coordinate_continuous (hd : 0 < δ) (hs : δ < 1/2)
    {t : FrameBase τ → ℝ} (ct : Continuous t) :
    Continuous (fun p => lineCoordinate K.curve (through K (wz K hd hs p)) (t p)) := by
  apply continuous_wrap (g := fun q : FrameBase τ × Time =>
    lineCoordinate K.curve (through K (q.2,unitChord K hd hs q.1)) (t q.1)) (start_continuous true)
  · let m (q : FrameBase τ × Time) : LineParam × ℝ :=
      ((q.2,unitChord K hd hs q.1),t q.1)
    have cm : Continuous m :=
      (continuous_snd.prodMk ((unitChord_continuous K hd hs).comp continuous_fst)).prodMk
        (ct.comp continuous_fst)
    have H := (line_normalization K).comp cm
    exact H
  · intro p
    have e : K.curve 0 = K.curve 1 := by simpa using (K.periodic 0).symm
    simp [through,e]

/-- The two unweighted increases of the line-distance coordinate. -/
def growth (hd : 0 < δ) (hs : δ < 1/2) (p : FrameBase τ) (i : Bool) :=
  increase K (wz K hd hs p) (start p i) (gap δ p i)

theorem growth_continuous (hd : 0 < δ) (hs : δ < 1/2) (i : Bool) :
    Continuous (fun p : FrameBase τ => growth K hd hs p i) := by
  have h : Continuous (fun p : FrameBase τ => start p i) := start_continuous i
  have H := wz_coordinate_continuous K hd hs (h.add (gap_continuous δ i))
  exact H.sub (wz_coordinate_continuous K hd hs h)

theorem growth_seam (hd : 0 < δ) (hs : δ < 1/2) (d : Icc τ (1-τ))
    (u : Bool → Time) (i : Bool) :
    growth K hd hs (topEdge d,u) i = growth K hd hs (bottom d,u) i := by
  unfold growth increase
  rw [wz_seam,start_seam,add_right_comm _ (1 : ℝ),line_add_one,line_add_one,add_sub_add_right_eq_sub]
  rfl

end
end Tame.Ray.Box
end

/-! ## SignedWindingOne -/
section

/-!
# From modular strip labels to a finite family of total winding one

This file uses Lean core alone. The geometric input left to prove is that
the separated strip admits no path-constant labeling with unit jump modulo
d, for each d ≥ 2. The labels need only be locally constant on the free
part. The theorem applies to the equivalence relation "equal or joined in
the free part", so points outside it cause no difficulty.
-/
namespace Tame.Winding
variable {W : Int → Prop}

/-- Finite sums of allowed integer windings, with repetitions. -/
def Total (W : Int → Prop) (n : Int) : Prop :=
  ∃ l : List Int, (∀ i ∈ l, W i) ∧ l.sum = n

theorem zero : Total W 0 := ⟨[],by simp, rfl⟩

theorem single {a : Int} (h : W a) : Total W a := by
  refine ⟨[a], ?_, by simp⟩
  intro i hi
  have : i = a := by simpa using hi
  exact this.symm ▸ h

theorem append {a b : Int} (ha : Total W a) (hb : Total W b) : Total W (a+b) := by
  obtain ⟨l,hl,rfl⟩ := ha
  obtain ⟨r,hr,rfl⟩ := hb
  refine ⟨l ++ r, ?_, ?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (hl i) (hr i)
  · clear hl
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

theorem reverse (sym : ∀ n, W n → W (-n)) {a : Int} (ha : Total W a) : Total W (-a) := by
  obtain ⟨l,hl,rfl⟩ := ha
  induction l with
  | nil => simpa using (zero (W := W))
  | cons x l ih =>
    have u := single (sym x (hl x (by simp)))
    have v := ih (fun i hi => hl i (List.mem_cons_of_mem x hi))
    rw [List.sum_cons, show -(x+l.sum) = -x + -l.sum by omega]
    exact append u v

theorem repeatNat {a : Int} (h : Total W a) (n : Nat) : Total W (a * n) := by
  induction n with
  | zero => simpa using (zero (W := W))
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    exact append ih h

theorem repeatInt (sym : ∀ n, W n → W (-n)) {a : Int} (h : Total W a)
    (n : Int) : Total W (a * n) := by
  cases n with
  | ofNat n => exact repeatNat h n
  | negSucc n =>
    rw [Int.negSucc_eq,Int.mul_neg]
    exact reverse sym (repeatNat h (n+1))

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m : Nat, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := sm
      exact ih k lt hk
    exact ⟨n,h,fun k hk => Nat.le_of_not_lt (fun lt => sm ⟨k,lt,hk⟩)⟩

/-- If no finite family has total winding one, some single modulus
annihilates every allowed winding. The all-zero case uses modulus two. -/
theorem common_divisor (sym : ∀ n, W n → W (-n)) (no : ¬ Total W 1) :
    ∃ d : Int, 2 ≤ d ∧ ∀ n, W n → d ∣ n := by
  by_cases pos : ∃ a, 0 < a ∧ Total W a
  · obtain ⟨a,ap,ha⟩ := pos
    let P (k : Nat) := 0 < k ∧ Total W (k : Int)
    obtain ⟨m,⟨mp,hm⟩,min⟩ := least P a.toNat
      ⟨by omega, by rw [Int.toNat_of_nonneg (by omega)]; exact ha⟩
    have ne : (m : Int) ≠ 1 := fun e => no (e ▸ hm)
    refine ⟨m,by omega,?_⟩
    intro n hn
    have hp : 0 < (m : Int) := by omega
    have hr : Total W (n % m) := by
      rw [Int.emod_def, Int.sub_eq_add_neg]
      exact append (single hn) (reverse sym (repeatInt sym hm _))
    have lo := Int.emod_nonneg n (Int.ne_of_gt hp)
    have hi := Int.emod_lt_of_pos n hp
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply Classical.byContradiction
    intro h
    have hmin := min (n % (m : Int)).toNat
      ⟨by omega,by rw [Int.toNat_of_nonneg lo]; exact hr⟩
    omega
  refine ⟨2,by decide,?_⟩
  intro n hn
  have x : ¬ 0 < n := fun h => pos ⟨n,h,single hn⟩
  have y : ¬ 0 < -n := fun h => pos ⟨-n,h,single (sym n hn)⟩
  exact ⟨0,by omega⟩

end Tame.Winding

namespace Tame.Winding

/-- The lifted strip with integer translations and the relation
"equal or joined by an unmarked path". -/
structure Strip (X : Type _) where
  shift : Int → X → X
  id : ∀ p, shift 0 p = p
  add : ∀ i j p, shift i (shift j p) = shift (j+i) p
  J : X → X → Prop
  refl : ∀ x, J x x
  symm : ∀ {x y}, J x y → J y x
  trans : ∀ {x y z}, J x y → J y z → J x z
  move : ∀ i {x y}, J x y → J (shift i x) (shift i y)

namespace Strip
variable {X : Type _} (S : Strip X)

/-- Ignore zero shifts so equality alone cannot produce a witness. -/
def wind (n : Int) : Prop := n ≠ 0 ∧ ∃ x, S.J x (S.shift n x)

/-- A residue label is constant along free paths and increases by one
across the seam. Integer representatives may be chosen arbitrarily. -/
def HasLabels (d : Int) : Prop :=
  ∃ k : X → Int, (∀ x, k (S.shift 1 x) % d = (k x + 1) % d) ∧
    ∀ x y, S.J x y → k x % d = k y % d

theorem labels_of_divisor {d : Int} (div : ∀ n, S.wind n → d ∣ n) : S.HasLabels d := by
  have unique {p q i j} (u : S.J (S.shift i p) q) (v : S.J (S.shift j p) q) :
      i % d = j % d := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    by_cases e : i - j = 0
    · rw [e,Int.zero_emod]
    apply Int.dvd_iff_emod_eq_zero.mp
    apply div
    refine ⟨e,S.shift j p,?_⟩
    rw [S.add,show j+(i-j) = i by omega]
    exact S.trans v (S.symm u)
  let orbit (p : X) := fun x => ∃ i, S.J (S.shift i x) p
  have exists_rep (p) : ∃ x, orbit p x := ⟨p,0,by rw [S.id]; exact S.refl p⟩
  let rep (p) := Classical.choose (exists_rep p)
  have same {p q} (e : orbit p = orbit q) : rep p = rep q := by
    let select (a : {f : X → Prop // ∃ x, f x}) := Classical.choose a.property
    exact congrArg select (show (⟨orbit p,exists_rep p⟩ : {f : X → Prop // ∃ x, f x}) =
      ⟨orbit q,exists_rep q⟩ from Subtype.ext e)
  have reach (p) : ∃ i, S.J (S.shift i (rep p)) p := Classical.choose_spec (exists_rep p)
  let k (p) := Classical.choose (reach p)
  have hk (p) : S.J (S.shift (k p) (rep p)) p := Classical.choose_spec (reach p)
  refine ⟨k,?_,?_⟩
  · intro p
    have eq : rep (S.shift 1 p) = rep p := by
      apply same
      funext x
      apply propext
      constructor
      · rintro ⟨i,hi⟩
        have g := S.move (-1) hi
        rw [S.add,S.add,show (1 : Int)+ -1 = 0 by decide,S.id] at g
        exact ⟨_,g⟩
      · rintro ⟨i,hi⟩
        exact ⟨i+1,by rw [← S.add]; exact S.move 1 hi⟩
    have u := hk (S.shift 1 p)
    rw [eq] at u
    have v := S.move 1 (hk p)
    rw [S.add] at v
    exact unique u v
  · intro p q hpq
    have eq : rep p = rep q := by
      apply same
      funext x
      apply propext
      exact ⟨fun ⟨i,hi⟩ => ⟨i,S.trans hi hpq⟩,fun ⟨i,hi⟩ => ⟨i,S.trans hi (S.symm hpq)⟩⟩
    have u := S.trans (hk p) hpq
    rw [eq] at u
    exact unique u (hk q)

end Strip
end Tame.Winding
end

/-! ## RayEscapes -/
section

/-! Realize the whole signed list by actual ray escapes.
The radius and paths refer to K itself. No exterior theorem is used.
The continuous escape estimates are adapted from BoxRay. -/
namespace Tame.Ray.Box
open Set Metric Filter Topology
open scoped OnePoint
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {P : Type*} [TopologicalSpace P] {R : Base τ × P → ℝ → Space}

/-- A loop traced in the metric tube, with an actual null homotopy
in the compactified complement. The two squares share their trace. -/
def RayEscape (ρ : ℝ) (n : ℤ) : Prop :=
  ∃ (a : Time → ℝ) (A : Time × Time → Space) (B : Time × Time → OnePoint Space),
    Continuous a ∧ a 1 = a 0 + n ∧ Continuous A ∧ Continuous B ∧
    (∀ t, A (0,t) = A (1,t)) ∧ (∀ t, B (0,t) = B (1,t)) ∧
    (∀ p, A p ∈ Tube K ρ) ∧ (∀ p, B p ∉ OnePoint.some '' range K.curve) ∧
    (∀ x, A (x,0) = K.curve (a x)) ∧ (∀ x, B (x,0) = ↑(A (x,1))) ∧
    (∀ x, B (x,1) = ∞)

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ} {u : X → P}

omit [TopologicalSpace P] in
/-- Continuity up to infinity with varying auxiliary parameters. -/
private theorem signed_escape_continuous (h : Lifted K (secant K) f z)
    (cR : Continuous (fun p : X × ℝ => R (z p.1,u p.1) p.2))
    (m : Margins K ρ τ σ)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) :
    Continuous (fun p : X × Time => escape K (slice R (u p.1)) f (z p.1) p.2) := by
  have cu : Continuous (fun p : X × ℝ => (p.1,min p.2 (lastStation K))) :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  have co : Continuous (fun p : X × ℝ => outside K (slice R (u p.1)) (z p.1) p.2) :=
    h.cS.add ((cR.comp cu).sub (h.cS.comp cu))
  rw [continuous_iff_continuousAt]
  intro p
  have ct : Continuous (fun q : X × Time => q.2.val) := continuous_snd.subtype_val
  by_cases top : p.2.val = 1
  · rw [ContinuousAt]
    rw [show escape K (slice R (u p.1)) f (z p.1) p.2 = ∞ from if_pos top,
        OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨_,hC⟩
    obtain ⟨B,hB⟩ := (isBounded_iff_subset_closedBall (K.curve 0)).mp hC.isBounded
    let A := σ + B + diam (range K.curve)
    have near : ∀ᶠ q : X × Time in 𝓝 p, A * (1-q.2.val) < q.2.val := by
      have hA : Continuous (fun q : X × Time => A * (1-q.2.val)) :=
        continuous_const.mul (continuous_const.sub ct)
      exact hA.continuousAt.eventually_lt ct.continuousAt (by simp [top])
    filter_upwards [near] with q hq
    by_cases atEnd : q.2.val = 1
    · exact Or.inr (show escape K (slice R (u q.1)) f (z q.1) q.2 = ∞ from if_pos atEnd)
    · left
      let r := f (z q.1) + q.2.val / (1-q.2.val)
      refine ⟨outside K (slice R (u q.1)) (z q.1) r,?_,(if_neg atEnd).symm⟩
      intro hmem
      have hb : dist (outside K (slice R (u q.1)) (z q.1) r) (K.curve 0) ≤ B := hB hmem
      have hp := (hf.bounds (z q.1)).1
      have hpos : 0 < 1-q.2.val := sub_pos.mpr (q.2.property.2.lt_of_ne atEnd)
      have hr : 0 ≤ r := add_nonneg hp.le (div_nonneg q.2.property.1 hpos.le)
      have hbot := outside_bound K (R := slice R (u q.1)) m (fun y => hclose (y,u q.1)) (z q.1) hr (mem_range_self (f := K.curve) 0)
      have hup : A < q.2.val / (1-q.2.val) := (lt_div_iff₀ hpos).mpr hq
      unfold A at hup
      unfold r at hbot hb
      linarith
  · have hdiv : ContinuousAt (fun q : X × Time => q.2.val / (1-q.2.val)) p :=
      ct.continuousAt.div (continuous_const.sub ct).continuousAt (sub_ne_zero.mpr (Ne.symm top))
    have cf : ContinuousAt (fun q : X × Time => f (z q.1) + q.2.val / (1-q.2.val)) p :=
      (h.cf.comp continuous_fst).continuousAt.add hdiv
    have cout := (OnePoint.continuous_coe.comp co).continuousAt.comp
      (continuous_fst.continuousAt.prodMk_nhds cf)
    apply cout.congr
    filter_upwards [ct.continuousAt.eventually_ne top] with q hq
    exact (if_neg hq).symm

/-- Preserve the integer, including its sign, along the perturbed family. -/
theorem rayEscape_of_path (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d u, R (topEdge d,u) = R (bottom d,u))
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ)
    {a : Time → ℝ} {d : Time → Icc τ (1-τ)} {v : Time → P} {n : ℤ}
    (ha : Continuous a) (hd : Continuous d) (hv : Continuous v)
    (ea : a 1 = a 0 + n) (ed : d 1 = d 0) (ev : v 1 = v 0)
    (hu : ∀ x, (loopBase a d x,v x) ∉ marks K (red τ) R f ∪ marks K (blue τ) R f) :
    RayEscape K ρ n := by
  let z := loopBase a d
  have H := loop_lifted K m.tau_pos (secant_continuous K m.tau_pos) (secant_periodic K)
    hf.continuous ef ha hd
  have ends : z 0 = z 1 := by simp only [z,loopBase,ea,ed,wrap_add]
  have cr : Continuous (fun p : Time × ℝ => R (z p.1,v p.1) p.2) := by
    apply continuous_wrap
      (g := fun q : (Time × ℝ) × Time => R ((q.2,d q.1.1),v q.1.1) q.1.2)
      (ha.comp continuous_fst)
    · exact cR.comp (((continuous_snd.prodMk (hd.comp continuous_fst.fst)).prodMk
        (hv.comp continuous_fst.fst)).prodMk continuous_fst.snd)
    · exact fun p => congrFun (eR (d p.1) (v p.1)).symm p.2
  have ci : Continuous (fun p : Time × Time => inside K (slice R (v p.1)) f (z p.1) p.2) := by
    have ct : Continuous (fun p : Time × Time => (p.1,p.2.val * f (z p.1))) :=
      continuous_fst.prodMk (continuous_snd.subtype_val.mul (H.cf.comp continuous_fst))
    have cu : Continuous (fun p : Time × Time => p.2.val) := continuous_snd.subtype_val
    have hh := (H.cS.comp ct).add (cu.smul ((cr.comp ct).sub (H.cS.comp ct)))
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, inside, slice, z] using! hh
  have close (x : Time) : ∀ b, ∀ t ∈ Icc 0 (lastStation K),
      dist (slice R (v x) b t) (secant K b t) ≤ σ := fun b => hclose (b,v x)
  refine ⟨(fun x => a x + (d x).val), _, _, (ha.add hd.subtype_val), ?_,
    ci, (signed_escape_continuous K H cr m hf hclose), ?_, ?_,
    (fun p => inside_mem K m hf (close p.1) _ _),
    (fun p => escape_avoids K m hs hf (close p.1) (z := z p.1) (hu p.1) p.2),
    ?_, ?_, (fun _ => escape_one K _)⟩
  · simp only [ea,ed]
    ring
  · intro s
    simp only [ev,ends]
  · intro s
    simp only [ev]
    exact congrArg (fun w => escape K (slice R (v 0)) f w s) ends
  · intro x
    rw [inside_zero]
    change K.curve (Int.fract (a x) + (d x).val) = _
    rw [Int.fract,sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := a x + (d x).val) ⌊a x⌋
  · intro x
    rw [inside_one,escape_zero K hf]

end
end Tame.Ray.Box

namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}

end
end Tame.Ray.Box
end

/-! ## TubeParam -/
section

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

variable {n : ℕ} [NeZero n]

def station (i : Fin n) (s : ℝ) := modOne (((i.val : ℝ) + s) / (n:ℝ))

theorem segment_open (t : ℝ) (ht : t ∈ Ico 0 1) : ∃ (i : Fin n) (s : ℝ),
    s ∈ Ico 0 1 ∧ ((i.val : ℝ) + s) / (n:ℝ) = t := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : 0 ≤ t * (n:ℝ) := mul_nonneg ht.1 hn.le
  let i : Fin n := ⟨⌊t * (n:ℝ)⌋₊,(Nat.floor_lt hn').mpr (by nlinarith [ht.2])⟩
  refine ⟨i,t * n - i.val,⟨sub_nonneg.mpr (Nat.floor_le hn'),?_⟩,?_⟩
  · exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  · rw [div_eq_iff hn.ne']
    ring

theorem station_surj (t : T) : ∃ (i : Fin n) (s : EdgeTime), station i s = t := by
  let u := AddCircle.equivIco (1:ℝ) 0 t
  obtain ⟨i,s,hs,e⟩ := segment_open (n:=n) u (by simpa using u.property)
  refine ⟨i,⟨s,hs⟩,?_⟩
  change modOne (((i.val:ℝ) + s) / (n:ℝ)) = _
  rw [e]
  exact (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply t

theorem station_end (i : Fin n) : station i 1 = station (i+1) 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    unfold station
    rw [Fin.val_add_one]
    split_ifs with h
    · subst i
      rw [Fin.val_last,Nat.cast_add,Nat.cast_one,div_self (by positivity : (k:ℝ)+1 ≠ 0)]
      simp [modOne]
    · simp

theorem station_unique {i j : Fin n} {s t : EdgeTime} (h : station i s = station j t) :
    i = j ∧ s = t := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have bound (k : Fin n) (u : EdgeTime) :
      ((k.val:ℝ) + u) / (n:ℝ) ∈ Ico 0 (0 + 1) := by
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) hn.le,?_⟩
    rw [div_lt_iff₀ hn]
    have r : (k.val:ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith [u.property.2]
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (bound i s) (bound j t)).mp h
  replace e := (div_left_inj' hn.ne').mp e
  have eq : i = j := by
    rcases lt_trichotomy i.val j.val with ij|ij|ij
    · have l : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast ij
      linarith [s.property.2,t.property.1]
    · exact Fin.ext ij
    · have l : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast ij
      linarith [t.property.2,s.property.1]
  subst j
  exact ⟨rfl,Subtype.ext (add_left_cancel e)⟩

end
end Tame.Tubular
end

/-! ## TubeGlue -/
section

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

/- Each parameter lies in exactly one half-open edge. -/
variable {n : ℕ} [NeZero n]

def label (n : ℕ) [NeZero n] (t : T) : Fin n × EdgeTime :=
  Classical.choose (show ∃ q : Fin n × EdgeTime, station q.1 q.2 = t by
    obtain ⟨i,s,e⟩ := station_surj (n:=n) t
    exact ⟨(i,s),e⟩)

theorem label_eq (i : Fin n) (s : EdgeTime) : label n (station i s) = (i,s) := by
  unfold label
  generalize_proofs H
  have h := station_unique (Classical.choose_spec H)
  exact Prod.ext h.1 h.2

end
end Tame.Tubular
end

/-! ## PolygonKnot -/
section

/-!
# The knot with a prescribed cyclic list of polygon vertices

The half-open station labels determine the map on the parameter circle.
The quotient of closed edges proves continuity, including at the seam.
Lifting to the real line preserves the given edge order and affine speed.
-/
namespace Tame
open Set Function Topology WeakSakuma Tubular
noncomputable section

private theorem polygon_circle {n : ℕ} [NeZero n] (v : Fin n → Space)
    (inj : Injective (polygonMap v)) :
    ∃ g : T → Space, Continuous g ∧ Injective g ∧ range g = range (polygonMap v) ∧
      ∀ (i : Fin n) (s : ℝ), s ∈ Icc (0:ℝ) 1 → g (station i s) = edge (v i) (v (i+1)) s := by
  let g := polygonMap v ∘ label n
  have read (i : Fin n) (s : EdgeTime) : g (station i s) = polygonMap v (i,s) := by
    simp only [g,comp_apply,label_eq]
  have closed (i : Fin n) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      g (station i s) = edge (v i) (v (i+1)) s := by
    rcases hs.2.eq_or_lt with e|lt
    · subst s
      rw [station_end,edge_one]
      exact (read (i+1) ⟨0,by simp⟩).trans (polygonMap_vertices _ _)
    exact read i ⟨s,hs.1,lt⟩
  refine ⟨g,?_,?_,?_,closed⟩
  · have eq : g ∘ SegmentCycle.angle = SegmentCycle.point v := by
      funext p
      change g (station p.1 p.2.val) = _
      rw [closed _ _ p.2.property]
      simp only [edge,SegmentCycle.point,sub_smul,one_smul,smul_sub]
      abel
    have q := IsQuotientMap.of_surjective_continuous
      (SegmentCycle.angle_surj (n := n)) SegmentCycle.angle_cont
    exact q.continuous_iff.mpr (by rw [eq]; exact SegmentCycle.point_cont v)
  · intro x y h
    obtain ⟨i,s,rfl⟩ := station_surj (n := n) x
    obtain ⟨j,t,rfl⟩ := station_surj (n := n) y
    rw [read,read] at h
    exact congrArg (fun p : Fin n × EdgeTime => station p.1 p.2.val) (inj h)
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨label n t,rfl⟩
  rintro _ ⟨⟨i,s⟩,rfl⟩
  exact ⟨station i s,read i s⟩

theorem polygon_knot {n : ℕ} (v : Fin (n+3) → Space) (inj : Injective (polygonMap v)) :
    ∃ K : Knot, range K.curve = range (polygonMap v) ∧
      ∀ (i : Fin (n+3)) (s : ℝ), s ∈ Icc (0:ℝ) 1 →
        K.curve (((i.val:ℝ)+s)/(n+3:ℝ)) = edge (v i) (v (i+1)) s := by
  obtain ⟨g,cg,ig,rg,read⟩ := polygon_circle v inj
  have per : Periodic (g ∘ modOne) 1 := by
    intro x
    simp [modOne]
  have embedded : InjOn (g ∘ modOne) (Ico 0 1) := by
    intro x hx y hy h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (x := x) (y := y) (by simpa using hx) (by simpa using hy)).mp (ig h)
  have sur : Surjective modOne := by
    intro t
    obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico t
    exact ⟨x,rfl⟩
  refine ⟨⟨g ∘ modOne,per,cg.comp modOne_cont,embedded⟩,(sur.range_comp g).trans rg,?_⟩
  intro i s hs
  change g (modOne (((i.val:ℝ)+s)/(n+3:ℝ))) = _
  simpa only [station,Nat.cast_add,Nat.cast_ofNat] using read i s hs

end
end Tame
end

/-! ## Tame.Embedded -/
section

/-!
# Embeddedness throughout the model family

For any four labels, an affine functional can distinguish a prescribed
one from the other three. The two spare columns supply the correction.
This detects the starting vertex of each half-open edge and then its
parameter. No knot-type recognition is used to prove injectivity.
-/
namespace Tame.Lift
open Model
noncomputable section

/-- Two spare labels suffice to separate a vertex from any other three. -/
theorem ordered_distinguish {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Ordered (changed p b d v w)) (i j k l : Fin 6) :
    ∃ a : Space →ᵃ[ℝ] ℝ, a (modelSpaceVertex p v w i) ≠ 0 ∧
      ∀ r ∈ ({j,k,l} : Set (Fin 6)), r ≠ i → a (modelSpaceVertex p v w r) = 0 := by
  have card : 1 < ({i,j,k,l} : Finset (Fin 6))ᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have h : ({i,j,k,l} : Finset (Fin 6)).card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨u,hu,y,hy,uy⟩ := Finset.one_lt_card.mp card
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hu hy
  obtain ⟨_,_,dep⟩ := choose_signs sec (Ne.symm hu.1) (Ne.symm hy.1) uy (fun _ => 0)
  let D := Classical.choice dep
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd D.kernel
  refine ⟨a,by rw [ha]; exact D.ne_u,?_⟩
  intro r hr ne
  rw [ha]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  apply D.support _ ne <;> grind

theorem scalar_edge (a : Space →ᵃ[ℝ] ℝ) (x y : Space) (t : ℝ) :
    a (edge x y t) = (1 - t) * a x + t * a y := by
  rw [a.decomp]
  simp only [Pi.add_apply,edge,map_add,map_smul,smul_eq_mul]
  ring

def Separates (Q : Fin 6 → Space) : Prop :=
  ∀ i j k l, ∃ a : Space →ᵃ[ℝ] ℝ, a (Q i) ≠ 0 ∧
    ∀ r ∈ ({j,k,l} : Set (Fin 6)), r ≠ i → a (Q r) = 0

private theorem move (i : Fin 6) : i + 1 ≠ i := by revert i; decide

theorem edge_starts {Q : Fin 6 → Space} (sep : Separates Q)
    {i j : Fin 6} {s t : EdgeTime}
    (eq : polygonMap Q (i,s) = polygonMap Q (j,t)) : i = j ∨ i = j + 1 := by
  by_contra bad
  obtain ⟨a,ne,h⟩ := sep i (i+1) j (j+1)
  have ev := congrArg a eq
  simp only [polygonMap,scalar_edge,h (i+1) (by simp) (move i),
    h j (by simp) (fun e => bad (.inl e.symm)),h (j+1) (by simp) (fun e => bad (.inr e.symm)),
    mul_zero,add_zero] at ev
  exact mul_ne_zero (sub_pos.mpr s.property.2).ne' ne ev

theorem Separates.embedded {Q : Fin 6 → Space} (sep : Separates Q) :
    Function.Injective (polygonMap Q) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have rev : ∀ a b : Fin 6, (a = b ∨ a = b+1) → (b = a ∨ b = a+1) → a = b := by decide
  have e := rev i j (edge_starts sep eq) (edge_starts sep eq.symm)
  subst j
  obtain ⟨a,ne,h⟩ := sep i (i+1) (i+1) (i+1)
  have ev := congrArg a eq
  simp only [polygonMap,scalar_edge,h (i+1) (by simp) (move i),mul_zero,add_zero] at ev
  have st : s = t := Subtype.ext (sub_right_inj.mp (mul_right_cancel₀ ne ev))
  rw [st]

/-- Qualitative minor signs suffice for embeddedness along a deformation. -/
theorem ordered_embedded {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Ordered (changed p b d v w)) :
    Function.Injective (polygonMap (fun i => modelSpaceVertex p v w (cyclicIndex i))) := by
  apply Separates.embedded
  intro i j k l
  obtain ⟨a,ne,h⟩ := ordered_distinguish hb hd sec (cyclicIndex i) (cyclicIndex j)
    (cyclicIndex k) (cyclicIndex l)
  refine ⟨a,ne,fun r hr hi => h _ ?_ (fun he => hi (cyclicIndex_bijective.1 he))⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl <;> simp

end
end Tame.Lift
end

/-! ## Tame.Chamber -/
section

/-!
# Interpolating ordered columns

The only frame needed for knot identification has parameter zero.
The signed coefficients and their row sums vary linearly on a segment.
-/
namespace Tame.Lift
open Model
noncomputable section

namespace Chamber

def blend (t : Time) (f g : Fin 6 → ℝ × ℝ) (i : Fin 6) :=
  (mix t (f i).1 (g i).1, mix t (f i).2 (g i).2)

abbrev Data := ℝ × Point

/-- Signed barycentric coefficients in frame order U, Z, W, A.
Do not divide by their signed sum until evaluating the vertex. -/
def total (u : Data) := -u.1 + u.2.1 + u.2.2.1 - u.2.2.2

def decode (u : Data) : Point :=
  ((u.2.1 + u.2.2.1) / total u, u.2.1 / total u, (u.1-u.2.2.2) / total u)

def cols (u z : Data) : Fin 6 → ℝ × ℝ :=
  ![(total u,0),(u.1,z.1),(u.2.1,z.2.1),(u.2.2.1,z.2.2.1),(u.2.2.2,z.2.2.2),(0,total z)]

theorem decode_row (q : Data) (ne : total q ≠ 0) :
    q.1 = ((decode q).1 - 1 + (decode q).2.2) / (2*(1/total q)) ∧
    q.2.1 = (decode q).2.1 / (1/total q) ∧
    q.2.2.1 = ((decode q).1 - (decode q).2.1) / (1/total q) ∧
    q.2.2.2 = ((decode q).1 - 1 - (decode q).2.2) / (2*(1/total q)) := by
  simp only [decode]
  repeat' apply And.intro
  all_goals field_simp
  all_goals (try unfold total); ring

theorem cols_decode {u z : Data} (hu : total u ≠ 0) (hz : total z ≠ 0) :
    cols u z = changed 0 (1/total u) (1/total z) (decode u) (decode z) := by
  obtain ⟨a,b,c,d⟩ := decode_row u hu
  obtain ⟨e,f,g,h⟩ := decode_row z hz
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨Prod.ext (one_div_one_div _).symm rfl, Prod.ext a e, ?_, ?_, Prod.ext d h,
    Prod.ext rfl (one_div_one_div _).symm⟩
  · change _ = changed 0 _ _ _ _ 2
    rw [changed,zero_mul,zero_mul,zero_add,zero_add]
    exact Prod.ext b f
  · change _ = changed 0 _ _ _ _ 3
    rw [changed,sub_zero,one_mul,one_mul]
    exact Prod.ext c g

def path (t : Time) (u z : Data) : Data :=
  (mix t u.1 z.1, mix t u.2.1 z.2.1, mix t u.2.2.1 z.2.2.1, mix t u.2.2.2 z.2.2.2)

theorem total_path (t : Time) (u z : Data) :
    total (path t u z) = mix t (total u) (total z) := by
  simp only [total,path,mix,mul_add,mul_sub,mul_neg]
  abel

theorem cols_path (t : Time) (u z u' z' : Data) :
    cols (path t u u') (path t z z') = blend t (cols u z) (cols u' z') := by
  have zero : mix t 0 0 = 0 := by simp [mix]
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨Prod.ext (total_path t u u') zero.symm, rfl, rfl, rfl, rfl,
    Prod.ext zero.symm (total_path t z z')⟩

def hex (u z : Data) (i : Fin 6) :=
  modelSpaceVertex 0 (decode u) (decode z) (cyclicIndex i)

theorem cont_space : Continuous toSpace := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨continuous_fst, continuous_snd.fst, continuous_snd.snd⟩

theorem cont_hex {u z : Time → Data}
    (cu : Continuous u) (cz : Continuous z)
    (hu : ∀ t, total (u t) ≠ 0) (hz : ∀ t, total (z t) ≠ 0) :
    Continuous (fun t => hex (u t) (z t)) := by
  have moving {x : Time → Data} (cx : Continuous x) (nx : ∀ t, total (x t) ≠ 0) :
      Continuous fun t => toSpace (decode (x t)) := by
    apply cont_space.comp
    unfold decode total
    fun_prop (disch := exact nx)
  have vertices : ∀ j, Continuous fun t => modelSpaceVertex 0 (decode (u t)) (decode (z t)) j := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    have fixed (i) : Continuous fun _ : Time => modelSpaceVertex 0 0 0 i := continuous_const
    exact ⟨moving cu hu, fixed 1, fixed 2, fixed 3, fixed 4, moving cz hz⟩
  exact continuous_pi fun i => vertices (cyclicIndex i)

theorem transfer {u z u' z' : Data}
    (hu : 0 < total u) (hz : 0 < total z) (hu' : 0 < total u') (hz' : 0 < total z')
    (h : ∀ t : Time, Ordered (blend t (cols u z) (cols u' z')))
    : TrefoilHexagon (hex u' z') ↔ TrefoilHexagon (hex u z) := by
  let F := fun t => hex (path t u u') (path t z z')
  have ru (t) : total (path t u u') ≠ 0 := by rw [total_path]; exact (mix_pos t hu hu').ne'
  have rz (t) : total (path t z z') ≠ 0 := by rw [total_path]; exact (mix_pos t hz hz').ne'
  have cf : Continuous F := by
    apply cont_hex _ _ ru rz <;> simp only [path, mix] <;> fun_prop
  have ef (t) : Function.Injective (polygonMap (F t)) := by
    have sec := h t
    rw [← cols_path, cols_decode (ru t) (rz t)] at sec
    exact ordered_embedded (one_div_ne_zero (ru t)) (one_div_ne_zero (rz t)) sec
  have e0 : F 0 = hex u z := by simp [F,path,mix]
  have e1 : F 1 = hex u' z' := by simp [F,path,mix]
  have iso := embedded_hexagon_path F cf ef
  rw [e0,e1] at iso
  exact ⟨fun ⟨_,m,h⟩ => ⟨e0 ▸ ef 0,m,iso.trans h⟩,
    fun ⟨_,m,h⟩ => ⟨e1 ▸ ef 1,m,iso.symm.trans h⟩⟩

end Chamber
end
end Tame.Lift
end

/-! ## Tame.StandardBraidView -/
section

/-! A half-turn exchanges the two halves of this hexagon.
At each double point of the planar diagram the two heights differ by two. -/
namespace Tame.OneHole.Extraction.SideDiagram

abbrev ScreenPlane := ℝ × ℝ

noncomputable def standardVertices : Fin 6 → Space :=
  ![!₂[-5,-1,-1], !₂[0,4,4], !₂[4,0,-4], !₂[-1,-5,1],
    !₂[-1,7,1], !₂[7,-1,-1]]

noncomputable def centered (p : Space) : ScreenPlane := (p 0,p 1)

end Tame.OneHole.Extraction.SideDiagram
end

/-! ## Tame.StandardTorusHeights -/
section

/-! Adapted from StandardTorusHeights.lean of the Fixed_Return project. -/
namespace Tame.OneHole.Extraction.SideDiagram
open Set
noncomputable section

/-- The heights on the half with x ≤ y, extended by swapping the coordinates.
The sign of the actual height is supplied by the choice of strand. -/
noncomputable def triangleUpperHeight (p : ScreenPlane) := (3-min p.1 p.2)/4
noncomputable def pentagonUpperHeight (p : ScreenPlane) := min (max p.1 p.2) |p.2-p.1|

noncomputable def closedCentered (i : Fin 6) (s : ℝ) : ScreenPlane × ℝ :=
  let x := edge (standardVertices i) (standardVertices (i+1)) s
  (centered x,x 2)


end
end Tame.OneHole.Extraction.SideDiagram
end

/-! ## Tame.StandardTorusProfiles -/
section

/-! Adapted from StandardTorusProfiles.lean of the Fixed_Return project. -/
namespace Tame.OneHole.Extraction.SideDiagram
open Set
noncomputable section

/-- In the coordinates s = x + y and d = |y - x| the two radial
profiles and their comparison are symmetric. -/
def triangleGauge (p : ScreenPlane) : ℝ :=
  max ((|p.2-p.1|-(p.1+p.2))/2) ((p.1+p.2)/6)

def pentagonGauge (p : ScreenPlane) : ℝ :=
  max (|p.2-p.1|/4) (max ((p.1+p.2)/4) ((-|p.2-p.1|-(p.1+p.2))/2))

theorem gauges_swap (x y : ℝ) :
    triangleGauge (y,x) = triangleGauge (x,y) ∧
    pentagonGauge (y,x) = pentagonGauge (x,y) := by
  simp only [triangleGauge,pentagonGauge,add_comm y x,abs_sub_comm x y,and_self]

theorem gauges_pos {p : ScreenPlane} (pn : p ≠ 0) : 0 < triangleGauge p ∧ 0 < pentagonGauge p := by
  have a := le_abs_self (p.2-p.1)
  have b := neg_le_abs (p.2-p.1)
  constructor <;> by_contra! h <;>
    simp only [triangleGauge,pentagonGauge,max_le_iff] at h <;>
    apply pn <;> apply Prod.ext <;> change _ = (0:ℝ) <;> linarith

theorem gauges_continuous : Continuous triangleGauge ∧ Continuous pentagonGauge := by
  constructor
  · unfold triangleGauge; fun_prop
  · unfold pentagonGauge; fun_prop

theorem gauges_smul (p : ScreenPlane) {t : ℝ} (ht : 0 ≤ t) :
    triangleGauge (t • p) = t * triangleGauge p ∧
    pentagonGauge (t • p) = t * pentagonGauge p := by
  constructor <;>
    simp only [triangleGauge,pentagonGauge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      ← mul_sub,← mul_add,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht,
      ← mul_div_assoc, ← mul_neg]

end
end Tame.OneHole.Extraction.SideDiagram
end

/-! ## Tame.StandardTorusLiftedProfile -/
section

/-! Adapted from StandardTorusLiftedProfile.lean of the Fixed_Return project. -/
namespace Tame.OneHole.Extraction.SideDiagram
open Set
noncomputable section
set_option maxHeartbeats 1500000

def Over (p : ScreenPlane) (z : ℝ) : Prop :=
  ∃ w ∈ range (polygonMap standardVertices), (centered w,w 2) = (p,z)

/-- The half-turn sends vertex i to vertex 3-i, reversing edge traversal. -/
theorem Over.turn {p : ScreenPlane} {z : ℝ} (h : Over p z) : Over p.swap (-z) := by
  let F (x : Space) : Space := !₂[x 1,x 0,-x 2]
  have symm (i : Fin 6) : F (standardVertices i) = standardVertices (3-i) := by
    revert i
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,hw,e⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨F w,?_,rfl⟩
  rw [polygon_trace] at hw ⊢
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨2-i,1-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,?_⟩
  have shift : (2:Fin 6)-i+1 = 3-i := (add_sub_right_comm 2 1 i).symm
  rw [shift,show (2:Fin 6)-i = 3-(i+1) by rw [add_comm i,← sub_sub]; rfl,← symm,← symm]
  ext j
  revert j
  simp [F,edge,Fin.forall_fin_succ,add_comm]

private theorem lift_of_edge {x y z : ℝ} (i : Fin 6) (s d : ℝ)
    (hd : 0 < d) (hs : s ∈ Icc 0 d) (e : closedCentered i (s/d) = ((x,y),z)) :
    Over (x,y) z := by
  refine ⟨edge (standardVertices i) (standardVertices (i+1)) (s/d), ?_, e⟩
  rw [polygon_trace]
  exact mem_iUnion.mpr ⟨i,s/d,⟨div_nonneg hs.1 hd.le,(div_le_one hd).mpr hs.2⟩,rfl⟩

theorem Over.upper {x y z : ℝ} (s : x ≤ y)
    (h : (triangleGauge (x,y) = 1 ∧ z = triangleUpperHeight (x,y)) ∨
         (pentagonGauge (x,y) = 1 ∧ z = pentagonUpperHeight (x,y))) : Over (x,y) z := by
  -- The horizontal side is the half-turn of this same vertical side.
  have side {u : ℝ} (i : -5 ≤ u) (j : u ≤ 7) : Over (-1,u) 1 := by
    refine lift_of_edge 3 (u+5) 12 (by norm_num)
      ⟨by simpa [add_comm] using neg_le_iff_add_nonneg.mp i,(add_le_add_left j 5).trans (by norm_num)⟩ ?_
    norm_num [closedCentered,centered,edge,standardVertices,Fin.reduceFinMk]
    constructor <;> ring
  have diff := abs_of_nonneg (sub_nonneg.mpr s)
  rcases h with ⟨g,rfl⟩|⟨g,rfl⟩
  case' inl =>
    simp only [triangleUpperHeight,min_eq_left s]
    simp only [triangleGauge,diff,show (y-x-(x+y))/2 = -x by ring,max_eq_iff] at g
    rcases g with ⟨face,lo⟩|⟨face,lo⟩ <;> rw [face] at lo
    · obtain rfl : x = -1 := neg_eq_iff_eq_neg.mp face
      norm_num
      rw [div_le_one (by norm_num)] at lo
      exact side (le_trans (by norm_num) s) (by linarith)
    obtain rfl : y = 6-x := eq_sub_of_add_eq' ((div_eq_one_iff_eq (by norm_num)).mp face)
    refine lift_of_edge 4 (x+1) 8 (by norm_num) ⟨by linarith only [lo],by linarith only [s]⟩ ?_
  case' inr =>
    simp only [pentagonUpperHeight,max_eq_right s,diff]
    simp only [pentagonGauge,diff,show (-(y-x)-(x+y))/2 = -y by ring] at g
    obtain ⟨top,lo,hi⟩ := (by simpa only [max_le_iff,div_le_one (by norm_num : (0:ℝ)<4)] using g.le :
      y-x ≤ 4 ∧ x+y ≤ 4 ∧ -y ≤ 1)
    rw [max_eq_iff,max_eq_iff] at g
    rcases g with ⟨face,_⟩|⟨⟨face,_⟩|⟨face,_⟩,_⟩
    case' inl =>
      obtain rfl : y = 4+x := sub_eq_iff_eq_add.mp ((div_eq_one_iff_eq (by norm_num)).mp face)
      have sign : x ≤ 0 := by linarith only [lo]
      rw [min_eq_left (le_sub_iff_add_le.mpr (add_le_of_nonpos_right sign))]
      refine lift_of_edge 0 (x+5) 5 (by norm_num) ⟨by linarith only [hi],add_le_of_nonpos_left sign⟩ ?_
    case' inr.inr.inl =>
      obtain rfl : y = 4-x := eq_sub_of_add_eq' ((div_eq_one_iff_eq (by norm_num)).mp face)
      have sign : 0 ≤ x := by linarith only [top]
      rw [min_eq_right (sub_le_self _ sign)]
      refine lift_of_edge 1 x 4 (by norm_num) ⟨sign,by linarith only [s]⟩ ?_
    case' inr.inr.inr =>
      obtain rfl : y = -1 := neg_eq_iff_eq_neg.mp face
      rw [min_eq_left ((by norm_num : (-1:ℝ) ≤ 0).trans (sub_nonneg.mpr s))]
      exact (side (show -5 ≤ x by linarith) (s.trans (by norm_num))).turn
  all_goals
    norm_num [closedCentered,centered,edge,standardVertices,Fin.reduceFinMk]
    repeat' apply And.intro
    all_goals ring

end
end Tame.OneHole.Extraction.SideDiagram
end

/-! ## Tame.TorusBase -/
section

/-!
# Plane motions and the compact torus trefoil

Adapted from the Fixed_Return project, Trefoil/TorusDiagram,
Trefoil/PlaneMotion and InscribedTrefoilWithHole.
-/
namespace Tame.Diagram
open Set
abbrev Plane := ℝ × ℝ

def planar (x : Space) : Plane := (x 0,x 1)
def liftPoint (p : Plane) (h : ℝ) : Space := !₂[p.1,p.2,h]

def heightChart : Space ≃ₜ (ℝ × Plane) where
  toFun x := (x 2, planar x)
  invFun p := liftPoint p.2 p.1
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by unfold planar; fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k
    fin_cases k <;> simp <;> fun_prop

/-- Use the same height coordinates for the horizontal and vertical motions. -/
theorem diagram_motion (H : Time → (ℝ × Plane) ≃ₜ (ℝ × Plane))
    (cf : Continuous fun z : Time × ℝ × Plane => H z.1 z.2)
    (ci : Continuous fun z : Time × ℝ × Plane => (H z.1).symm z.2)
    (start : ∀ p, H 0 p = p) (S : Set Space) :
    AmbientIsotopic S ((fun x => heightChart.symm (H 1 (heightChart x))) '' S) := by
  have c := continuous_fst.prodMk (heightChart.continuous.comp
    (continuous_snd (X := Time)))
  refine ⟨fun t => (heightChart.trans (H t)).trans heightChart.symm,
    heightChart.symm.continuous.comp (cf.comp c),
    heightChart.symm.continuous.comp (ci.comp c),?_,rfl⟩
  intro x
  change heightChart.symm (H 0 (heightChart x)) = x
  rw [start,Homeomorph.symm_apply_apply]

theorem lift_plane_motion (F : Time → Plane ≃ₜ Plane)
    (cf : Continuous fun z : Time × Plane => F z.1 z.2)
    (ci : Continuous fun z : Time × Plane => (F z.1).symm z.2)
    (start : ∀ p, F 0 p = p) (S : Set Space) :
    AmbientIsotopic S ((fun x => liftPoint (F 1 (planar x)) (x 2)) '' S) :=
  diagram_motion (fun t => (Homeomorph.refl ℝ).prodCongr (F t))
    (continuous_snd.fst.prodMk (cf.comp (continuous_fst.prodMk continuous_snd.snd)))
    (continuous_snd.fst.prodMk (ci.comp (continuous_fst.prodMk continuous_snd.snd)))
    (fun p => Prod.ext rfl (start p.2)) S

end Tame.Diagram

namespace Tame.Diagram
open Set Real

noncomputable def radius (t : ℝ) := 2+cos (3*t)
noncomputable def torusScreen (t : ℝ) : ℝ × ℝ := (radius t*cos (2*t),radius t*sin (2*t))
noncomputable def torusHeight (t : ℝ) := sin (3*t)

end Tame.Diagram

namespace Tame.OneHole
open Set Diagram Real
noncomputable def refPoint (m : Bool) (t : ℝ) : Space :=
  liftPoint (torusScreen t) (if m then -torusHeight t else torusHeight t)

private theorem ref_range (m : Bool) : range (refPoint m) = torusTrefoil m := rfl

theorem ref_period (m : Bool) : Function.Periodic (refPoint m) (2*π) := by
  intro t
  have s (n : ℕ) : sin ((n:ℝ)*(t+2*π)) = sin ((n:ℝ)*t) := by
    rw [mul_add, sin_add_nat_mul_two_pi]
  have c (n : ℕ) : cos ((n:ℝ)*(t+2*π)) = cos ((n:ℝ)*t) := by
    rw [mul_add, cos_add_nat_mul_two_pi]
  have c2 := c 2; have c3 := c 3; have s2 := s 2; have s3 := s 3
  norm_num at c2 c3 s2 s3
  simp only [refPoint,torusScreen,radius,torusHeight,c2,c3,s2,s3]

theorem continuous_refPoint (m : Bool) : Continuous (refPoint m) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi; intro i
  cases m <;> fin_cases i <;> simp [torusScreen,radius,torusHeight] <;> fun_prop

instance compactRef (m : Bool) : CompactSpace (torusTrefoil m) := by
  apply isCompact_iff_compactSpace.mp
  rw [←ref_range,←(ref_period m).image_Icc (by positivity) 0]
  exact isCompact_Icc.image (continuous_refPoint m)

end Tame.OneHole
end

/-! ## Tame.StandardTorusPhase -/
section

/- Adapted from Fixed_Return, StandardTorusPhase.lean. -/
namespace Tame.Diagram.StandardMatch
open Real Set
noncomputable section

noncomputable def mirrorPoint (t : ℝ) : torusTrefoil true :=
  ⟨liftPoint (torusScreen t) (-torusHeight t), ⟨t,rfl⟩⟩

/-- Equal projections give the same radius and the same double angle. -/
theorem screen {s t : ℝ} (e : torusScreen s = torusScreen t) :
    cos (3*s) = cos (3*t) ∧ (cos (2*s),sin (2*s)) = (cos (2*t),sin (2*t)) := by
  have pos (x : ℝ) : 0 < radius x := by unfold radius; linarith [neg_one_le_cos (3*x)]
  have len (x : ℝ) : √((torusScreen x).1^2+(torusScreen x).2^2) = radius x := by
    simp only [torusScreen,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq (pos x).le]
  have r : radius s = radius t := by rw [←len,e,len]
  rw [torusScreen,torusScreen,r,Prod.mk.injEq] at e
  exact ⟨add_left_cancel r,Prod.ext (mul_left_cancel₀ (pos t).ne' e.1)
    (mul_left_cancel₀ (pos t).ne' e.2)⟩

/-- The original angle is the difference of the triple and double angles. -/
theorem phase (t : ℝ) : (cos t,sin t) =
    (cos (3*t)*cos (2*t)+sin (3*t)*sin (2*t),sin (3*t)*cos (2*t)-cos (3*t)*sin (2*t)) := by
  rw [←cos_sub,←sin_sub,show 3*t-2*t=t by ring]

theorem common_phase {s t : ℝ} (e : torusScreen s = torusScreen t)
    (h : sin (3*s) = sin (3*t)) : (cos s,sin s) = (cos t,sin t) := by
  obtain ⟨r,d⟩ := screen e
  obtain ⟨a,b⟩ := Prod.mk.inj d
  rw [phase,phase t,r,h,a,b]

end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusRadial -/
section

/- Adapted from Fixed_Return, StandardTorusRadial.lean. -/
namespace Tame.Diagram.TwoStrand
open Set Filter
open scoped Topology
noncomputable section

def fraction (u : ℝ) : ℝ := min 1 (max 0 u)

def rayMap (a b c d x : ℝ) : ℝ :=
  (c/a) * min x a + (d-c) * fraction ((x-a)/(b-a)) + max 0 (x-b)

theorem rayMap_low {a b c d x : ℝ} (ab : a ≤ b) (xa : x ≤ a) :
    rayMap a b c d x = (c/a)*x := by
  simp [rayMap, fraction, min_eq_left xa, max_eq_left (sub_nonpos.mpr (xa.trans ab)),
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xa) (sub_nonneg.mpr ab))]

theorem rayMap_high {a b c d x : ℝ} (ha : 0<a) (ab : a≤b) (same : a=b → c=d)
    (bx : b≤x) : rayMap a b c d x = d+(x-b) := by
  rcases ab.eq_or_lt with e|e
  · subst b; specialize same rfl; subst d
    simp [rayMap, fraction, min_eq_right bx, max_eq_right (sub_nonneg.mpr bx), ha.ne']
  · have frac : 1 ≤ (x-a)/(b-a) := (one_le_div (sub_pos.mpr e)).mpr (sub_le_sub bx le_rfl)
    simp [rayMap,fraction,min_eq_right (ab.trans bx), max_eq_right (sub_nonneg.mpr bx),
      max_eq_right (zero_le_one.trans frac), min_eq_left frac, ha.ne']

/-- Use the fraction of the interval as a common parameter on the middle stretch. -/
private theorem rayMap_middle {a b c d t : ℝ} (ha : 0<a) (ab : a<b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    rayMap a b c d (a+(b-a)*t) = c+(d-c)*t := by
  have l := le_add_of_nonneg_right (a:=a) (mul_nonneg (sub_nonneg.mpr ab.le) ht.1)
  have u : a+(b-a)*t ≤ b := by
    rw [add_comm,←le_sub_iff_add_le]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ab.le) ht.2
  simp [rayMap,fraction,min_eq_right l,max_eq_left (sub_nonpos.mpr u),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr ab.ne'),ht.1,ht.2,ha.ne']

theorem rayMap_laws {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (ab : a≤b) (cd : c≤d)
    (collapsed : a=b ↔ c=d) (x : ℝ) :
    rayMap c d a b (rayMap a b c d x) = x ∧ rayMap a b a b x = x := by
  by_cases left : x ≤ a
  · have le : c/a*x ≤ c := by
      rw [div_mul_eq_mul_div,div_le_iff₀ ha]
      exact mul_le_mul_of_nonneg_left left hc.le
    rw [rayMap_low ab left, rayMap_low cd le,rayMap_low ab left]
    constructor <;> field_simp
  by_cases right : b ≤ x
  · rw [rayMap_high ha ab collapsed.mp right,
        rayMap_high hc cd collapsed.mpr (le_add_of_nonneg_right (sub_nonneg.mpr right)),
        rayMap_high ha ab id right]
    simp
  have ax := lt_of_not_ge left
  have xb := lt_of_not_ge right
  have h := ax.trans xb
  have k := lt_of_le_of_ne cd (fun e => h.ne (collapsed.mpr e))
  let t := (x-a)/(b-a)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ax.le) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub xb.le le_rfl)⟩
  have e : x=a+(b-a)*t := by simp [t,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  rw [e,rayMap_middle ha h ht,rayMap_middle hc k ht,rayMap_middle ha h ht]
  exact ⟨rfl,rfl⟩

theorem continuous_rayMap {X : Type*} [TopologicalSpace X] {a b c d x : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cd : Continuous d)
    (cx : Continuous x) (ha : ∀ p, 0 < a p) (order : ∀ p, c p ≤ d p)
    (same : ∀ p, a p=b p → c p=d p) :
    Continuous fun p => rayMap (a p) (b p) (c p) (d p) (x p) := by
  unfold rayMap
  apply Continuous.add _ (continuous_const.max (cx.sub cb))
  apply Continuous.add ((cc.div ca (fun p => (ha p).ne')).mul (cx.min ca))
  rw [continuous_iff_continuousAt]
  intro p
  by_cases e : a p = b p
  · have f := same p e
    rw [ContinuousAt]
    simp only [f,sub_self,zero_mul]
    apply squeeze_zero (fun y => mul_nonneg (sub_nonneg.mpr (order y)) (le_min zero_le_one (le_max_left _ _)))
    · intro y
      exact mul_le_of_le_one_right (sub_nonneg.mpr (order y)) (min_le_left _ _)
    · have h := (cd.sub cc).continuousAt (x:=p)
      change Tendsto (fun y => d y-c y) (𝓝 p) (𝓝 (d p-c p)) at h
      simpa only [f,sub_self] using h
  · have k := (cx.sub ca).continuousAt.div (cb.sub ca).continuousAt (sub_ne_zero.mpr (Ne.symm e))
    exact (cd.sub cc).continuousAt.mul (continuousAt_const.min (continuousAt_const.max k))

theorem rayMap_nonneg {a b c d x : ℝ} (ha : 0<a) (hc : 0<c) (cd : c≤d) (hx : 0≤x) :
    0 ≤ rayMap a b c d x := by
  unfold rayMap
  exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hc.le ha.le) (le_min hx ha.le))
    (mul_nonneg (sub_nonneg.mpr cd) (le_min zero_le_one (le_max_left _ _)))) (le_max_left _ _)

theorem rayMap_marks {a b c d : ℝ} (ha : 0<a) (ab : a≤b) (same : a=b → c=d) :
    rayMap a b c d a = c ∧ rayMap a b c d b = d := by
  rw [rayMap_low ab le_rfl,rayMap_high ha ab same le_rfl]
  simp [ha.ne']

/-- Use the Euclidean unit circle, the directions of the torus diagram. -/
def directions : Set Plane := {v | v.1^2+v.2^2=1}

theorem direction_bounds (v : directions) :
    v.val.1 ∈ Icc (-1:ℝ) 1 ∧ v.val.2 ∈ Icc (-1:ℝ) 1 := by
  have h : v.val.1^2+v.val.2^2=1 := v.property
  exact ⟨abs_le.mp <| (sq_le_one_iff_abs_le_one _).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans h.le),
    abs_le.mp <| (sq_le_one_iff_abs_le_one _).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans h.le)⟩

theorem compact_directions : IsCompact directions := by
  have cl : IsClosed directions :=
    isClosed_eq (by fun_prop : Continuous fun v : Plane => v.1^2+v.2^2) continuous_const
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset cl
    (show directions ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 from ?_)
  exact fun v h => direction_bounds ⟨v,h⟩

def radius (p : Plane) := Real.sqrt (p.1^2+p.2^2)

theorem polar (p : Plane) : ∃ u : directions, radius p • u.val = p := by
  by_cases hp : p=0
  · subst p
    exact ⟨⟨(1,0),by norm_num [directions]⟩,by simp [radius]⟩
  have h : radius p ^ 2 = p.1^2+p.2^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have r : radius p ≠ 0 := by
    intro e
    have q := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      (h.symm.trans (sq_eq_zero_iff.mpr e))
    exact hp (Prod.ext (sq_eq_zero_iff.mp q.1) (sq_eq_zero_iff.mp q.2))
  refine ⟨⟨(radius p)⁻¹ • p,?_⟩,smul_inv_smul₀ r _⟩
  change ((radius p)⁻¹*p.1)^2+((radius p)⁻¹*p.2)^2=1
  rw [mul_pow,mul_pow,←mul_add,inv_pow]
  rw [←h,inv_mul_cancel₀ (pow_ne_zero _ r)]

def direction (p : Plane) : directions := (polar p).choose

theorem direction_spec (p : Plane) : radius p • (direction p).val = p := (polar p).choose_spec

def mapPlane (a b c d : directions → ℝ) (p : Plane) : Plane :=
  let u := direction p
  rayMap (a u) (b u) (c u) (d u) (radius p) • u.val

theorem mapPlane_ray {a b c d : directions → ℝ}
    (ha : ∀ u, 0<a u) (ab : ∀ u, a u≤b u) (u : directions) {x : ℝ} (hx : 0≤x) :
    mapPlane a b c d (x • u.val) = rayMap (a u) (b u) (c u) (d u) x • u.val := by
  have r : radius (x • u.val) = x := by
    unfold radius
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,←mul_add,
      show u.val.1^2+u.val.2^2=1 from u.property,mul_one,Real.sqrt_sq hx]
  unfold mapPlane
  simp only [r]
  rcases hx.eq_or_lt with e|e
  · subst x
    simp only [rayMap_low (ab _) (ha _).le,mul_zero,zero_smul]
  have m := direction_spec (x • u.val)
  simp only [r] at m
  have eq : direction (x • u.val)=u := by
    apply Subtype.ext
    simpa only [inv_smul_smul₀ e.ne'] using congrArg (fun y : Plane => x⁻¹ • y) m
  rw [eq]

theorem mapPlane_inverse {a b c d : directions → ℝ}
    (ha : ∀ u, 0<a u) (hc : ∀ u, 0<c u) (ab : ∀ u, a u≤b u) (cd : ∀ u, c u≤d u)
    (collapse : ∀ u, a u=b u ↔ c u=d u) (p : Plane) :
    mapPlane c d a b (mapPlane a b c d p)=p := by
  obtain ⟨u,h⟩ := polar p
  have r : 0 ≤ radius p := Real.sqrt_nonneg _
  conv_lhs => rw [←h]
  rw [mapPlane_ray ha ab u r,mapPlane_ray hc cd u (rayMap_nonneg (ha u) (hc u) (cd u) r),
    (rayMap_laws (ha u) (hc u) (ab u) (cd u) (collapse u) _).1,h]

/-- The graph of possible directions is closed, including all directions
over zero. Project away the compact circle to check continuity there too. -/
theorem continuous_mapPlane {a b c d : Time → directions → ℝ}
    (ca : Continuous (Function.uncurry a)) (cb : Continuous (Function.uncurry b))
    (cc : Continuous (Function.uncurry c)) (cd : Continuous (Function.uncurry d))
    (ha : ∀ t u, 0<a t u) (ab : ∀ t u, a t u≤b t u) (order : ∀ t u, c t u ≤ d t u)
    (same : ∀ t u, a t u=b t u → c t u=d t u) :
    Continuous (fun t : Time × Plane => mapPlane (a t.1) (b t.1) (c t.1) (d t.1) t.2) := by
  let _ : CompactSpace directions := isCompact_iff_compactSpace.mp compact_directions
  let f (z : (Time × Plane) × directions) :=
    rayMap (a z.1.1 z.2) (b z.1.1 z.2) (c z.1.1 z.2) (d z.1.1 z.2) (radius z.1.2) • z.2.val
  have j : Continuous (fun z : (Time × Plane) × directions => (z.1.1,z.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have r : Continuous (fun z : (Time × Plane) × directions => radius z.1.2) := by
    unfold radius; fun_prop
  have v : Continuous fun z : (Time × Plane) × directions => z.2.val :=
    continuous_subtype_val.comp continuous_snd
  have cf : Continuous f := (continuous_rayMap (ca.comp j) (cb.comp j) (cc.comp j) (cd.comp j) r
    (fun z => ha z.1.1 z.2) (fun z => order z.1.1 z.2) (fun z => same z.1.1 z.2)).smul v
  rw [continuous_iff_isClosed]
  intro S h
  convert isClosedMap_fst_of_compactSpace _
    ((isClosed_eq (r.smul v) continuous_fst.snd).inter (h.preimage cf)) using 1
  ext z
  constructor
  · intro m
    exact ⟨(z,direction z.2),⟨direction_spec z.2,m⟩,rfl⟩
  rintro ⟨⟨t,u⟩,⟨e,m⟩,rfl⟩
  change radius t.2 • u.val=t.2 at e
  change mapPlane (a t.1) (b t.1) (c t.1) (d t.1) t.2 ∈ S
  rw [←e,mapPlane_ray (ha _) (ab _) u (show 0≤radius t.2 from Real.sqrt_nonneg _)]
  exact m

open Tame.Lift.Chamber (mix mix_lt mix_pos)

private theorem mix_order (t : Time) {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (same : a=b ↔ c=d) :
    mix t a c ≤ mix t b d ∧ (a=b ↔ mix t a c = mix t b d) := by
  rcases hab.eq_or_lt with h|h
  · have k := same.mp h; simp [h,k]
  · have k := lt_of_le_of_ne hcd (fun e => h.ne (same.mpr e))
    have less := mix_lt t h k
    exact ⟨less.le,iff_of_false h.ne less.ne⟩

theorem mapPlane_id (a b : directions → ℝ) (ha : ∀ u, 0<a u)
    (ab : ∀ u, a u≤b u) (p : Plane) : mapPlane a b a b p=p := by
  dsimp only [mapPlane]
  rw [(rayMap_laws (ha (direction p)) (ha (direction p)) (ab (direction p)) (ab (direction p)) Iff.rfl _).2]
  exact direction_spec p

private def familyHomeo (f g : Time → Plane → Plane)
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (inv : ∀ t, Function.LeftInverse (g t) (f t))
    (rinv : ∀ t, Function.RightInverse (g t) (f t)) (t : Time) : Plane ≃ₜ Plane where
  toFun := f t
  invFun := g t
  left_inv := inv t
  right_inv := rinv t
  continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := cg.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 400000 in

theorem radial_ambient_motion (a b c d : C(directions,ℝ))
    (ha : ∀ u, 0<a u) (hc : ∀ u, 0<c u) (ab : ∀ u, a u≤b u) (cd : ∀ u, c u≤d u)
    (collapse : ∀ u, a u=b u ↔ c u=d u) (S : Set Space) :
    AmbientIsotopic S ((fun x =>
      liftPoint (mapPlane a b c d (planar x)) (x 2)) '' S) := by
  let c' (t : Time) (u : directions) := mix t (a u) (c u)
  let d' (t : Time) (u : directions) := mix t (b u) (d u)
  have ct : Continuous (Function.uncurry c') := by dsimp [Function.uncurry,c',mix]; fun_prop
  have dt : Continuous (Function.uncurry d') := by dsimp [Function.uncurry,d',mix]; fun_prop
  have hp (t : Time) (u : directions) : 0<c' t u := mix_pos t (ha u) (hc u)
  have law (t : Time) (u : directions) : c' t u ≤ d' t u ∧ (a u=b u ↔ c' t u=d' t u) :=
    mix_order t (ab u) (cd u) (collapse u)
  have mf : Continuous (fun z : Time × Plane => mapPlane a b (c' z.1) (d' z.1) z.2) :=
    continuous_mapPlane (a := fun _ => a) (b := fun _ => b) (c := c') (d := d')
      (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd) ct dt
      (fun _ => ha) (fun _ => ab) (fun t u => (law t u).1) (fun t u => (law t u).2.mp)
  have mi : Continuous (fun z : Time × Plane => mapPlane (c' z.1) (d' z.1) a b z.2) :=
    continuous_mapPlane (c := fun _ => a) (d := fun _ => b) (a := c') (b := d') ct dt
      (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd) hp
      (fun t u => (law t u).1) (fun _ => ab) (fun t u => (law t u).2.mpr)
  let f (t : Time) : Plane → Plane := mapPlane a b (c' t) (d' t)
  let g (t : Time) : Plane → Plane := mapPlane (c' t) (d' t) a b
  have I (t : Time) : Function.LeftInverse (g t) (f t) :=
    mapPlane_inverse (a := a) (b := b) (c := c' t) (d := d' t)
      ha (hp t) ab (fun u => (law t u).1) (fun u => (law t u).2)
  have J (t : Time) : Function.RightInverse (g t) (f t) :=
    mapPlane_inverse (a := c' t) (b := d' t) (c := a) (d := b)
      (hp t) ha (fun u => (law t u).1) ab (fun u => (law t u).2.symm)
  let F := familyHomeo f g mf mi I J
  have start (p : Plane) : F 0 p=p := by
    change mapPlane a b (c' 0) (d' 0) p=p
    have x : c' 0 = a.toFun := by funext v; simp [c',mix]
    have y : d' 0 = b.toFun := by funext v; simp [d',mix]
    rw [x,y]; exact mapPlane_id a b ha ab p
  have finish : ∀ p, F 1 p = mapPlane a b c d p := by
    intro p; change mapPlane a b (c' 1) (d' 1) p=_
    have x : c' 1 = c.toFun := by funext v; simp [c',mix]
    have y : d' 1 = d.toFun := by funext v; simp [d',mix]
    rw [x,y]; rfl
  have result := lift_plane_motion F mf mi start S
  convert result using 2
  congr 1
  rw [finish]

end
end Tame.Diagram.TwoStrand
end

/-! ## Tame.StandardTorusTarget -/
section

/- Adapted from Fixed_Return, StandardTorusTarget.lean. -/
namespace Tame.Diagram.StandardMatch
open Real Set
noncomputable section

/-- The two radii are 2 ± this signed displacement. The half-angle
factor is the nonnegative representative of the cosine. -/
def offset (u : ℝ) := (2*u-1) * √((1+u)/2)

def radiusGap (u : ℝ) := |offset u|

theorem radiusGap_continuous : Continuous radiusGap := by unfold radiusGap offset; fun_prop

theorem triple_offset (t : ℝ) : cos (3*t) = (2*cos (2*t)-1)*cos t := by
  rw [cos_two_mul,cos_three_mul]; ring

theorem offset_cos (t : ℝ) : offset (cos (2*t)) = (2*cos (2*t)-1)*|cos t| := by
  rw [offset,show (1+cos (2*t))/2 = cos t ^ 2 by
    rw [cos_two_mul,add_sub_cancel,mul_div_cancel_left₀ _ two_ne_zero],sqrt_sq_eq_abs]

theorem radiusGap_cos (t : ℝ) : radiusGap (cos (2*t))=|cos (3*t)| := by
  rw [radiusGap,offset_cos,triple_offset,abs_mul,abs_abs,abs_mul]

theorem radiusGap_vanishes {u : ℝ} (hu : -1≤u) :
    radiusGap u=0 ↔ u= -1 ∨ u=1/2 := by
  have n : 0 ≤ 1+u := by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hu
  rw [radiusGap,abs_eq_zero,offset,mul_eq_zero,sqrt_eq_zero (div_nonneg n zero_le_two),or_comm,
    sub_eq_zero,eq_div_iff two_ne_zero,mul_comm 2 u,div_eq_zero_iff,or_iff_left two_ne_zero,
    add_comm,add_eq_zero_iff_eq_neg]

end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusGaugeOrder -/
section

/-! # Comparing the radial sheets

The sloping triangle face lies strictly inside the pentagon bound.
Compare the remaining faces with the two oblique bounds on either
side of the diagonal. An extra equality occurs on the diagonal. -/
namespace Tame.OneHole.Extraction.SideDiagram
noncomputable section

theorem gauge_cut {p : ScreenPlane} (pn : p ≠ 0) :
    let x := 2*(p.1+p.2)
    let d := |p.2-p.1|
    (pentagonGauge p ≤ triangleGauge p ↔ x ≤ d) ∧
    (pentagonGauge p < triangleGauge p ↔ x < d ∧ d ≠ 0) := by
  dsimp only [triangleGauge,pentagonGauge]
  have b : (p.1+p.2)/4 ≤ pentagonGauge p := (le_max_left _ _).trans (le_max_right _ _)
  have top : (p.1+p.2)/6 < pentagonGauge p := by
    rcases le_or_gt (p.1+p.2) 0 with n|n
    · exact (div_nonpos_of_nonpos_of_nonneg n (by norm_num)).trans_lt (gauges_pos pn).2
    exact (div_lt_div_of_pos_left n (by norm_num) (by norm_num)).trans_le b
  unfold pentagonGauge at top
  rw [le_max_iff,lt_max_iff,or_iff_left top.not_ge,or_iff_left top.not_gt]
  -- Only the gap to the diagonal face can change sign.
  generalize hd : |p.2-p.1| = d
  generalize p.1+p.2 = u
  have n : 0 ≤ d := hd ▸ abs_nonneg (p.2-p.1)
  have lower (h : 2*u ≤ d) : u/4 ≤ d/4 :=
    div_le_div_of_nonneg_right (((le_div_iff₀' zero_lt_two).mpr h).trans (half_le_self n)) (by norm_num)
  have eq : (d-u)/2 = d/4 + (d-2*u)/4 := by ring
  have a : d/4 ≤ (d-u)/2 ↔ 2*u ≤ d := by
    rw [eq,le_add_iff_nonneg_right,le_div_iff₀ (by norm_num),zero_mul,sub_nonneg]
  have f : d/4 < (d-u)/2 ↔ 2*u < d := by
    rw [eq,lt_add_iff_pos_right,div_pos_iff_of_pos_right (by norm_num),sub_pos]
  have l : (-d-u)/2 < (d-u)/2 ↔ d ≠ 0 := by
    rw [div_lt_div_iff_of_pos_right zero_lt_two,sub_lt_sub_iff_right,neg_lt_self_iff,n.lt_iff_ne']
  simp only [max_le_iff,max_lt_iff]
  exact ⟨⟨fun h => a.mp h.1,fun h => ⟨a.mpr h,(lower h).trans (a.mpr h),
    div_le_div_of_nonneg_right (sub_le_sub_right (neg_le_self n) _) zero_le_two⟩⟩,
    ⟨fun h => ⟨f.mp h.1,l.mp h.2.2⟩,fun h =>
      ⟨f.mpr h.1,(lower h.1.le).trans_lt (f.mpr h.1),l.mpr h.2⟩⟩⟩

end
end Tame.OneHole.Extraction.SideDiagram
end

/-! ## Tame.StandardTorusMatching -/
section

/- Adapted from Fixed_Return, StandardTorusMatching.lean. -/
namespace Tame.Diagram.StandardMatch
open Real Set TwoStrand
noncomputable section

def alignCentered (p : Plane) : Plane :=
  (2*(p.1+p.2), √3*(p.2-p.1))

def unalignCentered (v : Plane) : Plane :=
  ((v.1/2-v.2/√3)/2,(v.1/2+v.2/√3)/2)

theorem align_unalign (v : Plane) : alignCentered (unalignCentered v)=v := by
  have h : √3≠0 := by positivity
  apply Prod.ext <;> dsimp [alignCentered,unalignCentered]
  · rw [← add_div, two_mul,add_halves,sub_add_add_cancel,add_halves]
  rw [← sub_div,add_sub_sub_cancel,add_self_div_two,mul_div_cancel₀ _ h]

theorem unalign_continuous : Continuous unalignCentered := by unfold unalignCentered; fun_prop

theorem unalign_nonzero {v : Plane} (h : v≠0) : unalignCentered v≠0 := by
  intro e; apply h
  rw [←align_unalign v,e]; apply Prod.ext <;> norm_num [alignCentered]

theorem ray_ne (v : directions) : v.val ≠ 0 := by
  intro e
  have h : v.val.1^2+v.val.2^2=1 := v.property
  simp [e] at h

open Tame.OneHole.Extraction.SideDiagram

/-- In the aligned coordinates the diagonal distance d satisfies
x² + 3d² = 1. The two sheets agree at x = d or on the negative axis. -/
theorem wedge_tests (v : directions) :
    let p := unalignCentered v.val
    (triangleGauge p < pentagonGauge p ↔ 1/2 < v.val.1) ∧
    (triangleGauge p = pentagonGauge p ↔ v.val.1 = -1 ∨ v.val.1 = 1/2) := by
  intro p
  let x := v.val.1
  let d := |p.2-p.1|
  have nn : 0 ≤ d := by unfold d; positivity
  have u : x^2 + 3*d^2 = 1 := by
    have a : x^2+v.val.2^2 = 1 := v.property
    have y : √3*(p.2-p.1) = v.val.2 := congrArg Prod.snd (align_unalign v.val)
    rw [← y,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at a
    unfold d
    rw [sq_abs,← a]
  have cmp : (x ≤ d ↔ x ≤ 1/2) ∧ (x < d ↔ x < 1/2) := by
    rcases le_or_gt 0 x with p|p
    · have hn : 0 ≤ (1:ℝ)/2 := by norm_num
      rw [←sq_le_sq₀ p nn,←sq_lt_sq₀ p nn,←sq_le_sq₀ p hn,←sq_lt_sq₀ p hn]
      constructor <;> constructor <;> intro h <;> linarith only [u,h]
    have l := p.trans_le nn
    have r := p.trans (show (0:ℝ)<1/2 from by norm_num)
    exact ⟨iff_of_true l.le r.le,iff_of_true l r⟩
  have z : d = 0 ↔ x = 1 ∨ x = -1 := by
    rw [← sq_eq_one_iff]
    constructor
    · intro e; simpa [e] using u
    intro e
    exact sq_eq_zero_iff.mp (by linarith only [e,u])
  have m : 2*(p.1+p.2) = x := congrArg Prod.fst (align_unalign v.val)
  obtain ⟨le,lt⟩ := gauge_cut (unalign_nonzero (ray_ne v))
  change pentagonGauge p ≤ triangleGauge p ↔ 2*(p.1+p.2) ≤ d at le
  change pentagonGauge p < triangleGauge p ↔ 2*(p.1+p.2) < d ∧ d ≠ 0 at lt
  rw [m,cmp.1] at le
  rw [m,cmp.2,ne_eq,z] at lt
  exact ⟨not_le.symm.trans ((not_congr le).trans not_le),by
    rw [eq_comm,eq_iff_le_not_lt,le,lt]
    change _ ↔ x = -1 ∨ x = 1/2
    constructor
    · rintro ⟨l,h⟩
      rcases l.eq_or_lt with e|e
      · exact .inr e
      exact .inl ((not_not.mp fun k => h ⟨e,k⟩).resolve_left
        (e.trans (half_lt_self zero_lt_one)).ne)
    rintro (h|h)
    · exact ⟨h.trans_le ((neg_nonpos.mpr zero_le_one).trans (half_pos zero_lt_one).le),
        fun m => m.2 (.inr h)⟩
    exact ⟨h.le,fun m => m.1.ne h⟩⟩

end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusSourceAngles -/
section

/- Adapted from Fixed_Return, StandardTorusSourceAngles.lean. -/
namespace Tame.Diagram.StandardMatch
open Set Real OneHole.Extraction.SideDiagram TwoStrand
noncomputable section

noncomputable def undoRay (t : ℝ) := unalignCentered (cos (2*t),sin (2*t))

noncomputable def sheetPoint (g : Plane → ℝ) (t : ℝ) : Plane := (g (undoRay t))⁻¹ • undoRay t

theorem undoRay_ne (t : ℝ) : undoRay t ≠ 0 :=
  unalign_nonzero (ray_ne ⟨(cos (2*t),sin (2*t)),cos_sq_add_sin_sq _⟩)

theorem sheet_gauge (t : ℝ) :
    triangleGauge (sheetPoint triangleGauge t)=1 ∧ pentagonGauge (sheetPoint pentagonGauge t)=1 := by
  obtain ⟨ht,hp⟩ := gauges_pos (undoRay_ne t)
  unfold sheetPoint
  rw [(gauges_smul _ (inv_nonneg.mpr ht.le)).1,(gauges_smul _ (inv_nonneg.mpr hp.le)).2]
  simp [ht.ne',hp.ne']

private theorem sheet_side {g : Plane → ℝ} {t : ℝ} (pg : 0<g (undoRay t)) :
    (0 ≤ sin (2*t) ↔ (sheetPoint g t).1 ≤ (sheetPoint g t).2) ∧
    (sin (2*t) ≤ 0 ↔ (sheetPoint g t).2 ≤ (sheetPoint g t).1) := by
  have key := congrArg Prod.snd (align_unalign (cos (2*t),sin (2*t)))
  change √3*((undoRay t).2-(undoRay t).1)=sin (2*t) at key
  have v : 0 < √3 := by positivity
  change (_ ↔ (g (undoRay t))⁻¹*(undoRay t).1≤(g (undoRay t))⁻¹*(undoRay t).2) ∧
    (_ ↔ (g (undoRay t))⁻¹*(undoRay t).2≤(g (undoRay t))⁻¹*(undoRay t).1)
  rw [mul_le_mul_iff_right₀ (inv_pos.mpr pg),mul_le_mul_iff_right₀ (inv_pos.mpr pg),←key,
    mul_nonneg_iff_of_pos_left v,sub_nonneg]
  exact ⟨Iff.rfl,by rw [← not_lt,mul_pos_iff_of_pos_left v,not_lt,sub_nonpos]⟩

theorem sheet_sides (t : ℝ) :
    (0≤sin (2*t) ↔ (sheetPoint triangleGauge t).1≤(sheetPoint triangleGauge t).2) ∧
    (sin (2*t)≤0 ↔ (sheetPoint triangleGauge t).2≤(sheetPoint triangleGauge t).1) ∧
    (0≤sin (2*t) ↔ (sheetPoint pentagonGauge t).1≤(sheetPoint pentagonGauge t).2) ∧
    (sin (2*t)≤0 ↔ (sheetPoint pentagonGauge t).2≤(sheetPoint pentagonGauge t).1) := by
  obtain ⟨ht,hp⟩ := gauges_pos (undoRay_ne t)
  exact ⟨(sheet_side ht).1,(sheet_side ht).2,sheet_side hp⟩
end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusLift -/
section

/-! Adapted from StandardTorusLift.lean of the Fixed_Return project. -/
namespace Tame.OneHole.Extraction.SideDiagram
open Set Real Tame.Diagram StandardMatch
noncomputable section

noncomputable def triangleMark (v : Plane) := (triangleGauge (unalignCentered v))⁻¹ • unalignCentered v
noncomputable def pentagonMark (v : Plane) := (pentagonGauge (unalignCentered v))⁻¹ • unalignCentered v

def branchHeight (c : ℝ) (v : Plane) :=
  if 0 ≤ c then triangleUpperHeight (triangleMark v) else -pentagonUpperHeight (pentagonMark v)

def polygonHeight (t : ℝ) :=
  let z := branchHeight (cos t) (cos (2*t),sin (2*t))
  if 0 ≤ sin t then z else -z

theorem seamMarks :
    triangleUpperHeight (triangleMark (1,0)) = 0 ∧ pentagonUpperHeight (pentagonMark (1,0)) = 0 ∧
    triangleUpperHeight (triangleMark (-1,0)) = 1 ∧ pentagonUpperHeight (pentagonMark (-1,0)) = -1 := by
  norm_num [triangleMark,pentagonMark,unalignCentered,triangleGauge,pentagonGauge,Prod.smul_mk,
    triangleUpperHeight,pentagonUpperHeight]

theorem continuous_polygonHeight : Continuous polygonHeight := by
  have cd : Continuous undoRay := unalign_continuous.comp (by fun_prop :
    Continuous fun x : ℝ => (cos (2*x),sin (2*x)))
  have cT : Continuous (sheetPoint triangleGauge) :=
    ((gauges_continuous.1.comp cd).inv₀ (fun x => (gauges_pos (undoRay_ne x)).1.ne')).smul cd
  have cP : Continuous (sheetPoint pentagonGauge) :=
    ((gauges_continuous.2.comp cd).inv₀ (fun x => (gauges_pos (undoRay_ne x)).2.ne')).smul cd
  obtain ⟨t,p,t',p'⟩ := seamMarks
  have c : Continuous fun x => branchHeight (cos x) (cos (2*x),sin (2*x)) := by
    apply continuous_if_le continuous_const continuous_cos
    · exact ((by unfold triangleUpperHeight; fun_prop : Continuous triangleUpperHeight).comp cT).continuousOn
    · exact ((by unfold pentagonUpperHeight; fun_prop : Continuous pentagonUpperHeight).comp cP).neg.continuousOn
    intro x e
    have h : (cos (2*x),sin (2*x)) = (-1,0) := by simp [cos_two_mul,sin_two_mul,←e]
    rw [h,t',p',neg_neg]
  apply continuous_if_le continuous_const continuous_sin c.continuousOn c.neg.continuousOn
  intro x e
  have h : (cos (2*x),sin (2*x)) = (1,0) := by simp [cos_two_mul_eq_one_sub,sin_two_mul,←e]
  simp only [Pi.neg_apply,h,branchHeight,t,p,neg_zero,ite_self]

end
end Tame.OneHole.Extraction.SideDiagram
end

/-! ## Tame.TorusLift -/
section

/-!
# Changing heights in a diagram

The height difference is constant on each fiber. Descend it to the
compact projection, extend it continuously, and translate along the fibers.
-/
namespace Tame.Diagram
open Set Topology

variable {X V : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace V] [T2Space V] [NormalSpace V]

theorem extend_fiber {Y : Type} [TopologicalSpace Y] [TietzeExtension.{0,0} Y]
    {p : X → V} (cp : Continuous p) (f : C(X,Y)) (same : Function.FactorsThrough f p) :
    ∃ B : C(V,Y), ∀ x, B (p x) = f x := by
  let P : C(X,range p) := ⟨rangeFactorization p,cp.rangeFactorization⟩
  have q : IsQuotientMap P :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective P.continuous
  have fac : Function.FactorsThrough f P := fun {_ _} e => same (congrArg Subtype.val e)
  obtain ⟨B,hB⟩ := (q.lift f fac).exists_restrict_eq (isCompact_range cp).isClosed
  exact ⟨B,fun x => (DFunLike.congr_fun hB (P x)).trans (DFunLike.congr_fun (q.lift_comp f fac) x)⟩

/-- One translation for the whole diagram, allowing repeated projected points. -/
theorem translate_height {u : X → ℝ × V} (cu : Continuous u) (h : C(X,ℝ))
    (same : ∀ x y, (u x).2 = (u y).2 → h x - (u x).1 = h y - (u y).1) :
    ∃ H : Time → (ℝ × V) ≃ₜ (ℝ × V),
      Continuous (fun z : Time × ℝ × V => H z.1 z.2) ∧
      Continuous (fun z : Time × ℝ × V => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧ ∀ x, H 1 (u x) = (h x,(u x).2) := by
  obtain ⟨B,eq⟩ := extend_fiber cu.snd ⟨fun x => h x - (u x).1,h.continuous.sub cu.fst⟩
    (fun {x y} => same x y)
  let H (t : Time) : (ℝ × V) ≃ₜ (ℝ × V) :=
    { toFun x := (x.1 + t.val * B x.2,x.2)
      invFun x := (x.1 - t.val * B x.2,x.2)
      left_inv x := by simp
      right_inv x := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have c : Continuous fun z : Time × ℝ × V => z.1.val * B z.2.2 := by fun_prop
  refine ⟨H,(continuous_snd.fst.add c).prodMk continuous_snd.snd,
    (continuous_snd.fst.sub c).prodMk continuous_snd.snd,fun x => ?_,fun x => ?_⟩
  · simp [H]
  · simp [H,eq x]

open OneHole Real in
theorem isotopic_of_torus_height (h : ℝ → ℝ) (ch : Continuous h)
    (same : ∀ s t, torusScreen s = torusScreen t →
      h s - -torusHeight s = h t - -torusHeight t) :
    AmbientIsotopic (range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (h x)))
      (torusTrefoil true) := by
  let v (x : Icc 0 (2*π)) := refPoint true x
  have hv : range v = torusTrefoil true := by
    rw [show range v = refPoint true '' Icc 0 (2*π) from range_domRestrict (refPoint true) (Icc 0 (2*π))]
    simpa only [zero_add] using! (ref_period true).image_Icc (by positivity) 0
  have cv : Continuous v := (continuous_refPoint true).comp continuous_subtype_val
  obtain ⟨H,c,d,start,eq⟩ := translate_height (heightChart.continuous.comp cv)
    ⟨_,ch.comp continuous_subtype_val⟩ (fun s t => same s t)
  apply AmbientIsotopic.symm
  convert diagram_motion H c d start (torusTrefoil true) using 1
  rw [← hv,← range_comp]
  exact congrArg range (funext fun x => congrArg heightChart.symm (eq x).symm)

end Tame.Diagram
end

/-! ## Tame.StandardTorusTrace -/
section

/- Adapted from Fixed_Return, StandardTorusTrace.lean. -/
namespace Tame.Diagram.StandardMatch
open Real Set OneHole OneHole.Extraction.SideDiagram
noncomputable section

/-- Cut a putative larger knot at a missing point. The trefoil would
admit a continuous real coordinate separating every opposite pair. -/
private theorem whole_trefoil (K : Knot) (sub : torusTrefoil true ⊆ range K.curve) :
    range K.curve = torusTrefoil true := by
  refine Subset.antisymm ?_ sub
  rintro _ ⟨a,rfl⟩
  by_contra off
  let B := Icc a (a+1) ∩ K.curve ⁻¹' torusTrefoil true
  have cl : IsClosed (torusTrefoil true) := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have emb := Ray.turn_embedding K (cl.preimage K.continuous) (a := a) off
  have im : range (fun t : B => K.curve t) = torusTrefoil true :=
    (range_domRestrict K.curve B).trans (Ray.turn_image K sub a)
  let e := emb.toHomeomorph.trans (Homeomorph.setCongr im)
  let f (t : ℝ) := (e.symm (mirrorPoint t)).val
  have cm : Continuous mirrorPoint := (continuous_refPoint true).subtype_mk _
  have c : Continuous f := (e.symm.continuous.comp cm).subtype_val
  have per : mirrorPoint (π+π) = mirrorPoint 0 := by
    apply Subtype.ext
    rw [← two_mul]
    change refPoint true (2*π) = refPoint true 0
    simpa using ref_period true 0
  obtain ⟨t,_,same⟩ := Ray.half_turn c pi_pos (congrArg (fun u => (e.symm u).val) per)
  have eq : mirrorPoint t = mirrorPoint (t+π) := e.symm.injective (Subtype.ext same)
  have d := common_phase (s := t) (t := t+π) (congrArg (fun u : torusTrefoil true => planar u.val) eq)
    (neg_injective (congrArg (fun u : torusTrefoil true => u.val 2) eq))
  rw [cos_add_pi,sin_add_pi,Prod.mk.injEq] at d
  nlinarith [cos_sq_add_sin_sq t,d.1,d.2]

/-- The same two ambient motions identify the entire curves once
one inclusion is known. -/
private theorem isotopic_of_inclusion {A B C : Set Space} (knot : ∃ K : Knot, range K.curve = A)
    (g : AmbientIsotopic A B) (h : AmbientIsotopic C (torusTrefoil true)) (sub : C ⊆ B) :
    AmbientIsotopic A (torusTrefoil true) := by
  suffices B = C by exact g.trans (this.symm ▸ h)
  obtain ⟨K,rfl⟩ := knot
  obtain ⟨G,_,_,_,rfl⟩ := g
  obtain ⟨J,_,_,_,e⟩ := h
  let one : Time := ⟨1,by constructor <;> norm_num⟩
  let H := (G one).trans (J one)
  let L : Knot := ⟨H ∘ K.curve,K.periodic.comp H,H.continuous.comp K.continuous,
    fun _ a _ b p => K.embedded a b (H.injective p)⟩
  have q : range L.curve = (J one) '' ((G one) '' range K.curve) := by
    rw [image_image,← range_comp]
    rfl
  apply (J one).injective.image_injective
  rw [← q,e]
  exact whole_trefoil L (by rw [q,← e]; exact image_mono sub)

theorem matched_inclusion (F : Plane → Plane)
    (tri : ∀ t, 0≤cos t → F (alignCentered (sheetPoint triangleGauge t))=torusScreen t)
    (pent : ∀ t, cos t≤0 → F (alignCentered (sheetPoint pentagonGauge t))=torusScreen t) :
    range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (polygonHeight x)) ⊆
      (fun w : Space => liftPoint (F (alignCentered (centered w))) (w 2)) ''
        range (polygonMap standardVertices) := by
    rintro _ ⟨u,rfl⟩
    let t := u.val
    let h := polygonHeight t
    have go {p : Plane} (scr : F (alignCentered p)=torusScreen t) (prof : Over p h) :
        liftPoint (torusScreen t) h ∈
          (fun w : Space => liftPoint (F (alignCentered (centered w))) (w 2)) ''
            range (polygonMap standardVertices) := by
      obtain ⟨w,hw,e⟩ := prof
      have eq₁ : centered w=p := congrArg Prod.fst e
      have eq₂ : w 2=h := congrArg Prod.snd e
      exact ⟨w,hw, by dsimp only; rw [eq₁,eq₂,scr]⟩
    obtain ⟨gt,gp⟩ := sheet_gauge t
    obtain ⟨st,lt,sp,lp⟩ := sheet_sides t
    by_cases c : 0 ≤ cos t
    · apply go (tri t c)
      simp only [h,polygonHeight,branchHeight,c,ite_true]
      split_ifs with k
      · exact Over.upper (st.mp (by rw [sin_two_mul]; positivity)) (.inl ⟨gt,rfl⟩)
      have side := lt.mp (by
        rw [sin_two_mul]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos zero_le_two (le_of_not_ge k)) c)
      simpa only [triangleUpperHeight,min_comm] using!
        (Over.upper side (.inl ⟨(gauges_swap ..).1.trans gt,rfl⟩)).turn
    apply go (pent t (le_of_not_ge c))
    simp only [h,polygonHeight,branchHeight,c,ite_false]
    split_ifs with k
    · have side := lp.mp (by
        rw [sin_two_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge c))
      simpa only [pentagonUpperHeight,max_comm,abs_sub_comm] using!
        (Over.upper side (.inr ⟨(gauges_swap ..).2.trans gp,rfl⟩)).turn
    rw [neg_neg]
    exact Over.upper (sp.mp (by
      rw [sin_two_mul]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (le_of_not_ge k)) (le_of_not_ge c))) (.inr ⟨gp,rfl⟩)

theorem standard_isotopic_of_marks (F : Plane → Plane)
    (knot : ∃ K : Knot, range K.curve = (fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices))
    (motion : ∀ S : Set Space, AmbientIsotopic S ((fun x => liftPoint (F (planar x)) (x 2)) '' S))
    (tri : ∀ t, 0≤cos t → F (alignCentered (sheetPoint triangleGauge t))=torusScreen t)
    (pent : ∀ t, cos t≤0 → F (alignCentered (sheetPoint pentagonGauge t))=torusScreen t)
    (last : AmbientIsotopic
      (range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (polygonHeight x)))
      (torusTrefoil true)) :
    AmbientIsotopic ((fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices)) (torusTrefoil true) := by
  have second := motion ((fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) ''
    range (polygonMap standardVertices))
  rw [image_image] at second
  exact isotopic_of_inclusion knot second last (matched_inclusion F tri pent)
end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusRadialMatch -/
section

/- Adapted from Fixed_Return, StandardTorusRadialMatch.lean. -/
namespace Tame.Diagram.StandardMatch
open Set Real Tame.OneHole.Extraction.SideDiagram TwoStrand
noncomputable section

def triangularRadius : C(directions,ℝ) :=
  ⟨fun v => (triangleGauge (unalignCentered v.val))⁻¹,
    ((gauges_continuous.1.comp unalign_continuous).comp continuous_subtype_val).inv₀
      (fun v => (gauges_pos (unalign_nonzero (ray_ne v))).1.ne')⟩

def pentagonalRadius : C(directions,ℝ) :=
  ⟨fun v => (pentagonGauge (unalignCentered v.val))⁻¹,
    ((gauges_continuous.2.comp unalign_continuous).comp continuous_subtype_val).inv₀
      (fun v => (gauges_pos (unalign_nonzero (ray_ne v))).2.ne')⟩

def torusInnerRadius : C(directions,ℝ) :=
  ⟨fun v => 2-radiusGap v.val.1,continuous_const.sub (radiusGap_continuous.comp continuous_subtype_val.fst)⟩

def torusOuterRadius : C(directions,ℝ) :=
  ⟨fun v => 2+radiusGap v.val.1,continuous_const.add (radiusGap_continuous.comp continuous_subtype_val.fst)⟩

theorem gap_le_one {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : radiusGap x ≤ 1 := by
  have eq := cos_arccos hx.1 hx.2
  let t := arccos x/2
  have angle : 2*t=arccos x := by dsimp [t]; ring
  have range := radiusGap_cos t
  rw [angle,eq] at range
  rw [range]; exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩

theorem radius_profile_properties (v : directions) :
    0<triangularRadius v ∧ 0<pentagonalRadius v ∧ 0<torusInnerRadius v ∧
    torusInnerRadius v≤torusOuterRadius v ∧
    (triangularRadius v=pentagonalRadius v ↔ torusInnerRadius v=torusOuterRadius v) := by
  have pn := unalign_nonzero (ray_ne v)
  have g := gauges_pos pn
  have bounds := (direction_bounds v).1
  have cap := gap_le_one bounds
  have nonneg : 0≤radiusGap v.val.1 := abs_nonneg _
  refine ⟨inv_pos.mpr g.1,inv_pos.mpr g.2,?_,?_,?_⟩
  · exact sub_pos.mpr (cap.trans_lt one_lt_two)
  · exact (sub_le_self _ nonneg).trans (le_add_of_nonneg_right nonneg)
  change (triangleGauge (unalignCentered v.val))⁻¹ = (pentagonGauge (unalignCentered v.val))⁻¹ ↔
    2-radiusGap v.val.1 = 2+radiusGap v.val.1
  rw [inv_inj,(wedge_tests v).2]
  rw [sub_eq_add_neg,add_right_inj,neg_eq_self,radiusGap_vanishes bounds.1]

theorem aligned_radial_match :
    ∃ F : Plane → Plane,
      (∀ S : Set Space, AmbientIsotopic S ((fun p => liftPoint (F (planar p)) (p 2)) '' S)) ∧
      ∀ v : directions,
        F ((min (triangularRadius v) (pentagonalRadius v)) • v.val)=torusInnerRadius v • v.val ∧
        F ((max (triangularRadius v) (pentagonalRadius v)) • v.val)=torusOuterRadius v • v.val := by
  let a : C(directions,ℝ) := ⟨fun v => min (triangularRadius v) (pentagonalRadius v),
    triangularRadius.continuous.min pentagonalRadius.continuous⟩
  let b : C(directions,ℝ) := ⟨fun v => max (triangularRadius v) (pentagonalRadius v),
    triangularRadius.continuous.max pentagonalRadius.continuous⟩
  have pos (v) : 0 < a v := lt_min (radius_profile_properties v).1 (radius_profile_properties v).2.1
  have ab (v) : a v ≤ b v := (min_le_left _ _).trans (le_max_left _ _)
  have e (v) : a v=b v ↔ torusInnerRadius v=torusOuterRadius v :=
    (inf_eq_sup (a := triangularRadius v) (b := pentagonalRadius v)).trans
      (radius_profile_properties v).2.2.2.2
  refine ⟨mapPlane a b torusInnerRadius torusOuterRadius,radial_ambient_motion a b _ _ pos
    (fun v => (radius_profile_properties v).2.2.1) ab
    (fun v => (radius_profile_properties v).2.2.2.1) e,?_⟩
  intro v
  obtain ⟨lo,hi⟩ := rayMap_marks (pos v) (ab v) (e v).mp
  change mapPlane a b _ _ (a v • v.val) = _ ∧ mapPlane a b _ _ (b v • v.val) = _
  rw [mapPlane_ray pos ab v (pos v).le,mapPlane_ray pos ab v ((pos v).le.trans (ab v)),lo,hi]
  exact ⟨rfl,rfl⟩

end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusSheetMatch -/
section

/- Adapted from Fixed_Return, StandardTorusSheetMatch.lean. -/
namespace Tame.Diagram.StandardMatch
open Set Real Tame.OneHole.Extraction.SideDiagram TwoStrand
noncomputable section

def angularRay (t : ℝ) : directions := ⟨(cos (2*t),sin (2*t)),cos_sq_add_sin_sq _⟩

theorem alignCentered_smul (a : ℝ) (p : Plane) : alignCentered (a • p)=a • alignCentered p := by
  apply Prod.ext <;> dsimp [alignCentered] <;> ring

private theorem tri_is_outer (t : ℝ) :
    pentagonalRadius (angularRay t)<triangularRadius (angularRay t) ↔ 1/2<cos (2*t) := by
  let p := unalignCentered (angularRay t).val
  have pn := unalign_nonzero (ray_ne (angularRay t))
  have g := gauges_pos pn
  change (pentagonGauge p)⁻¹ < (triangleGauge p)⁻¹ ↔ _
  rw [inv_lt_inv₀ g.2 g.1, (wedge_tests (angularRay t)).1]
  rfl

theorem matched_torus_sheets :
    ∃ F : Plane → Plane, (∀ S : Set Space, AmbientIsotopic S
        ((fun p => liftPoint (F (planar p)) (p 2)) '' S)) ∧
      (∀ t : ℝ, 0≤cos t → F (alignCentered ((triangleGauge (unalignCentered (angularRay t).val))⁻¹ •
        unalignCentered (angularRay t).val))=torusScreen t) ∧
      (∀ t : ℝ, cos t≤0 → F (alignCentered ((pentagonGauge (unalignCentered (angularRay t).val))⁻¹ •
        unalignCentered (angularRay t).val))=torusScreen t) := by
  obtain ⟨F,ambient,marks⟩ := aligned_radial_match
  have both (t : ℝ) :
      F (triangularRadius (angularRay t) • (angularRay t).val) =
        (2 + offset (cos (2*t))) • (angularRay t).val ∧
      F (pentagonalRadius (angularRay t) • (angularRay t).val) =
        (2 - offset (cos (2*t))) • (angularRay t).val := by
    have m := marks (angularRay t)
    change _ = (2 - |offset (cos (2*t))|) • (angularRay t).val ∧
      _ = (2 + |offset (cos (2*t))|) • (angularRay t).val at m
    by_cases outer : 1/2 < cos (2*t)
    · have lt := (tri_is_outer t).mpr outer
      rw [min_eq_right lt.le,max_eq_left lt.le,abs_of_nonneg
        (show 0 ≤ offset (cos (2*t)) from mul_nonneg (by linarith) (sqrt_nonneg _))] at m
      exact m.symm
    have le := le_of_not_gt (fun h => outer ((tri_is_outer t).mp h))
    rw [min_eq_left le,max_eq_right le,abs_of_nonpos
      (show offset (cos (2*t)) ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)),
      sub_neg_eq_add,← sub_eq_add_neg] at m
    exact m
  refine ⟨F,ambient,?_,?_⟩
  · intro t ct
    have m := (both t).1
    rw [offset_cos,abs_of_nonneg ct,← triple_offset] at m
    rw [alignCentered_smul,align_unalign]
    exact m
  intro t ct
  have m := (both t).2
  rw [offset_cos,abs_of_nonpos ct,mul_neg,sub_neg_eq_add,← triple_offset] at m
  rw [alignCentered_smul,align_unalign]
  exact m

end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusCrossingOrder -/
section

/- Adapted from Fixed_Return, StandardTorusCrossingOrder.lean. -/
namespace Tame.Diagram.StandardMatch
open Set Real
open Tame.OneHole
noncomputable section

/-- The sine of 6t is determined by the double angle. It is twice
the sine of 3t times the common radial offset, so different heights
force this offset to vanish. Read the crossings on the unit circle. -/
private theorem crossing {s t : ℝ} (e : torusScreen s = torusScreen t)
    (lt : sin (3*t) < sin (3*s)) :
    cos (3*s) = 0 ∧ sin (3*s) = 1 ∧ sin (3*t) = -1 ∧
      ((cos (2*s),sin (2*s)) = (-1,0) ∨ (cos (2*s),sin (2*s)) = (1/2,√3/2) ∨
        (cos (2*s),sin (2*s)) = (1/2,-(√3/2))) := by
  obtain ⟨r,d⟩ := screen e
  have six : sin (2*(3*s)) = sin (2*(3*t)) := by
    rw [mul_left_comm,mul_left_comm 2 3 t,sin_three_mul,sin_three_mul,
      show sin (2*s) = sin (2*t) from congrArg Prod.snd d]
  rw [sin_two_mul,sin_two_mul,← r] at six
  have z : cos (3*s) = 0 :=
    (mul_eq_mul_right_iff.mp six).resolve_left (by linarith only [lt])
  have ends (u : ℝ) (c : cos (3*u) = 0) : sin (3*u) = 1 ∨ sin (3*u) = -1 :=
    sq_eq_one_iff.mp (by simpa [c] using sin_sq_add_cos_sq (3*u))
  refine ⟨z,(ends s z).resolve_right (ne_of_gt ((neg_one_le_sin _).trans_lt lt)),
    (ends t (r.symm.trans z)).resolve_left (ne_of_lt (lt.trans_le (sin_le_one _))),?_⟩
  rw [triple_offset] at z
  rcases mul_eq_zero.mp z with a|a
  · have c : cos (2*s) = 1/2 := by linarith
    have u : sin (2*s)^2 = (√3/2)^2 := by
      rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      have g := cos_sq_add_sin_sq (2*s)
      rw [c] at g
      linarith only [g]
    simp only [c,Prod.mk.injEq,true_and]
    exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp u)
  left
  simp [cos_two_mul,sin_two_mul,a]

open Tame.OneHole.Extraction.SideDiagram

private theorem profile_crossing_marks :
    ∀ y : ℝ, |y| = √3/2 →
      triangleUpperHeight (triangleMark (1/2,y)) = 1 ∧
      pentagonUpperHeight (pentagonMark (1/2,y)) = 3 := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  have e : √3/2/√3 = 1/2 := by rw [div_right_comm,div_self h]
  intro y eq
  have sq := (sq_abs y).symm.trans (congrArg (· ^ 2) eq)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with rfl|rfl <;>
    norm_num [triangleMark,pentagonMark,unalignCentered,neg_div,e,
      triangleGauge,pentagonGauge,Prod.smul_mk,triangleUpperHeight,pentagonUpperHeight]

/-- All three height differences are already two. -/
theorem matched_height_isotopy :
    AmbientIsotopic (range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (polygonHeight x)))
      (torusTrefoil true) := by
  apply isotopic_of_torus_height polygonHeight continuous_polygonHeight
  have strict (s t : ℝ) (e : torusScreen s = torusScreen t) (lt : sin (3*t) < sin (3*s)) :
      polygonHeight s - -torusHeight s = polygonHeight t - -torusHeight t := by
    obtain ⟨z,a,b,d⟩ := crossing e lt
    obtain ⟨h,k⟩ := screen e
    have nonneg : 0 ≤ √(3:ℝ)/2 := by positivity
    obtain ⟨tp,pp⟩ := profile_crossing_marks _ (abs_of_nonneg nonneg)
    obtain ⟨tn,pn⟩ := profile_crossing_marks _ ((abs_neg _).trans (abs_of_nonneg nonneg))
    obtain ⟨_,_,ts,ps⟩ := seamMarks
    have rt : 0 < √(3:ℝ)/2 := by positivity
    obtain ⟨c,u⟩ := Prod.mk.inj (phase s)
    obtain ⟨f,v⟩ := Prod.mk.inj (phase t)
    obtain ⟨l,r⟩ := Prod.mk.inj k
    simp only [polygonHeight,branchHeight,torusHeight,c,u,f,v,←l,←r,←h,z,a,b]
    rcases d with g|g|g <;> obtain ⟨m,n⟩ := Prod.mk.inj g <;>
      norm_num [m,n,not_le.mpr rt,rt.le,rt,tp,pp,tn,pn,ts,ps]
  intro s t e
  rcases lt_trichotomy (sin (3*t)) (sin (3*s)) with h|h|h
  · exact strict s t e h
  · obtain ⟨c,u⟩ := Prod.mk.inj (common_phase e h.symm)
    simp only [polygonHeight,branchHeight,torusHeight,c,u,(screen e).2,h]
  exact (strict t s e.symm h).symm

end
end Tame.Diagram.StandardMatch
end

/-! ## Tame.StandardTorusIdentification -/
section

/- Adapted from Fixed_Return, StandardTorusIdentification.lean. -/
namespace Tame.OneHole.Extraction.SideDiagram
open Set Diagram.StandardMatch

theorem aligned_standard_is_mirror_trefoil
    (knot : ∃ K : Knot, range K.curve = (fun w : Space => Diagram.liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices)) :
    AmbientIsotopic ((fun w : Space => Diagram.liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices)) (torusTrefoil true) := by
  obtain ⟨F,motion,tri,pent⟩ := matched_torus_sheets
  exact standard_isotopic_of_marks F knot motion tri pent matched_height_isotopy

end Tame.OneHole.Extraction.SideDiagram
end

/-! ## Tame.Identified -/
section

/-!
# The standard polygon belongs to the ordered chamber

In its four-vertex frame the standard polygon already has strictly
ordered columns. The radial identification therefore provides the
reference point for the whole chamber.
-/
namespace Tame.Lift.Chamber
open Model OneHole.Extraction.SideDiagram Diagram Diagram.StandardMatch
noncomputable section

def standardV : Data := (9,10,8,6)
def standardD : Data := (12,15,15,13)

/-- Clear the denominators separately in the two homogeneous rows. -/
theorem standard_totals : 0 < total standardV ∧ 0 < total standardD := by
  norm_num [standardV,standardD,total]

theorem standard_order : Ordered (cols standardV standardD) := by
  apply ordered_between_axes <;> norm_num [cols,standardV,standardD,total]

private def chart := frameMap (standardVertices 0) (standardVertices 1)
  (standardVertices 3) (standardVertices 4) 0

private theorem chart_bijective : Function.Bijective chart := by
  apply (frameMap_bijective_iff _ _ _ _ _).mpr
  let v : Fin 3 → Space := ![standardVertices 1 - standardVertices 0,
    standardVertices 3 - standardVertices 0,standardVertices 4 - standardVertices 0]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have nz : (Matrix.of (e ∘ v)).det ≠ 0 := by
    norm_num [Matrix.det_fin_three,v,e,standardVertices]
  have lin : LinearIndependent ℝ v :=
    LinearIndependent.of_comp e.toLinearMap (Matrix.linearIndependent_rows_of_det_ne_zero nz)
  simpa only [v,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union] using
    lin.span_eq_top_of_card_eq_finrank (by simp [Space])

private theorem chart_hex : chart ∘ hex standardV standardD = standardVertices := by
  have marks : chart (toSpace (decode standardV)) = standardVertices 2 ∧
      chart (toSpace (decode standardD)) = standardVertices 5 := by
    constructor <;> apply heightChart.injective <;> rw [chart,frameMap_apply] <;>
      norm_num [heightChart,planar,standardV,standardD,decode,total,standardVertices]
  exact funext (frame_image (p := 0) (v := decode standardV) (w := decode standardD)
    standardVertices marks.1 marks.2)

/-- Use the same affine transport for the change of screen coordinates
and the vertex frame. No path of plane motions is needed for the former. -/
private def screen : Space →ₗ[ℝ] Space where
  toFun x := liftPoint (alignCentered (planar x)) (x 2)
  map_add' x y := by
    apply heightChart.injective
    refine Prod.ext rfl ?_
    change alignCentered (planar (x+y)) = alignCentered (planar x) + alignCentered (planar y)
    ext <;> simp [alignCentered,planar] <;> ring
  map_smul' t x := by
    apply heightChart.injective
    exact Prod.ext rfl (alignCentered_smul t (planar x))

private def alignment : Space ≃ₗ[ℝ] Space :=
  have onto : Function.Surjective screen := by
    intro x
    refine ⟨liftPoint (unalignCentered (planar x)) (x 2), ?_⟩
    change liftPoint (alignCentered (unalignCentered (planar x))) (x 2) = x
    rw [align_unalign]
    exact heightChart.symm_apply_apply x
  LinearEquiv.ofBijective screen ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩

theorem standard_trefoil : TrefoilHexagon (hex standardV standardD) := by
  let e := (AffineEquiv.ofBijective chart_bijective).trans alignment.toAffineEquiv
  obtain ⟨v,d⟩ := standard_totals
  have ord := standard_order
  rw [cols_decode v.ne' d.ne'] at ord
  have emb : Function.Injective (polygonMap (hex standardV standardD)) :=
    ordered_embedded (one_div_ne_zero v.ne') (one_div_ne_zero d.ne') ord
  have base : TrefoilHexagon (e ∘ hex standardV standardD) := by
    have inj : Function.Injective (polygonMap (e ∘ hex standardV standardD)) := by
      rw [polygonMap_affine]
      exact e.injective.comp emb
    obtain ⟨K,range,_⟩ := polygon_knot (n := 3) _ inj
    refine ⟨inj,true,?_⟩
    have eq : Set.range (polygonMap (e ∘ hex standardV standardD)) =
        (fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) '' Set.range (polygonMap standardVertices) := by
      change Set.range (polygonMap (alignment.toAffineEquiv ∘ (chart ∘ hex standardV standardD))) = _
      rw [chart_hex,polygonMap_affine,Set.range_comp]
      rfl
    rw [eq]
    exact aligned_standard_is_mirror_trefoil ⟨K,range.trans eq⟩
  simpa only [Function.comp_def,AffineEquiv.symm_apply_apply] using base.affine e.symm

end
end Tame.Lift.Chamber
end

/-! ## Tame.ColumnCriterion -/
section

/-!
# Trefoil identification throughout the ordered chamber

For the first row take the smaller of the two entries at each
negative sign and the larger at each positive sign. Rescaling both
diagrams to this common row only increases the signed totals. The
remaining interpolation fixes the first row.
-/

namespace Tame.Lift
open Model
noncomputable section
namespace Chamber

/-- Linear interpolation towards positive multiples of the individual
columns preserves the strict signs of all pair determinants. -/
private theorem ordered_rescale {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f)
    (hs : ∀ i, ∃ c : ℝ, 0 < c ∧ (g i).1 = c * (f i).1 ∧ (g i).2 = c * (f i).2)
    (t : Time) : Ordered (blend t f g) := by
  have scale (i) : ∃ c : ℝ, 0 < c ∧ (blend t f g i).1 = c * (f i).1 ∧
      (blend t f g i).2 = c * (f i).2 := by
    obtain ⟨a,ha,hax,hay⟩ := hs i
    refine ⟨_, mix_pos t one_pos ha, ?_, ?_⟩ <;> simp only [blend,mix,hax,hay] <;> ring
  intro i j hij
  obtain ⟨a,ha,hax,hay⟩ := scale i
  obtain ⟨b,hb,hbx,hby⟩ := scale j
  rw [hax, hby, hbx, hay]
  convert mul_pos (mul_pos ha hb) (hf i j hij) using 1
  ring

/-- Interpolation of the second row with the first row fixed is linear
on all pair determinants. -/
private theorem ordered_vertical {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f) (hg : Ordered g)
    (hs : ∀ i, (g i).1 = (f i).1) (t : Time) : Ordered (blend t f g) := by
  have same (i) : (blend t f g i).1 = (f i).1 := by
    simp only [blend, mix, hs]
    ring
  intro i j hij
  rw [same, same]
  convert mix_pos t (hf i j hij) (hg i j hij) using 1
  simp only [blend, mix, hs]
  ring

private theorem positive {u z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) :
    (0 < u.1 ∧ 0 < z.1) ∧ (0 < u.2.1 ∧ 0 < z.2.1) ∧
    (0 < u.2.2.1 ∧ 0 < z.2.2.1) ∧ (0 < u.2.2.2 ∧ 0 < z.2.2.2) := by
  have pos (i : Fin 6) (hi : 0 < i) (hj : i < 5) :
      0 < (cols u z i).1 ∧ 0 < (cols u z i).2 := by
    have x := h i 5 hj
    have y := h 0 i hi
    rw [show cols u z 5 = (0,total z) by simp [cols],zero_mul,sub_zero] at x
    rw [show cols u z 0 = (total u,0) by simp [cols],mul_zero,sub_zero] at y
    exact ⟨pos_of_mul_pos_left x hz.le,pos_of_mul_pos_right y hu.le⟩
  exact ⟨pos 1 (by decide) (by decide),pos 2 (by decide) (by decide),
    pos 3 (by decide) (by decide),pos 4 (by decide) (by decide)⟩

private theorem adjust {u v z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) (a : 0 < v.1) (d : 0 < v.2.2.2)
    (l : v.1 ≤ u.1) (m : u.2.1 ≤ v.2.1) (n : u.2.2.1 ≤ v.2.2.1) (r : v.2.2.2 ≤ u.2.2.2) :
    ∃ w, 0 < total v ∧ 0 < total w ∧ ∀ t, Ordered (blend t (cols u z) (cols v w)) := by
  obtain ⟨i,j,k,s⟩ := positive hu hz h
  let w : Data := (v.1/u.1*z.1,v.2.1/u.2.1*z.2.1,v.2.2.1/u.2.2.1*z.2.2.1,v.2.2.2/u.2.2.2*z.2.2.2)
  have vp : 0 < total v :=
    hu.trans_le (sub_le_sub (add_le_add (add_le_add (neg_le_neg l) m) n) r)
  have wp : 0 < total w := hz.trans_le (sub_le_sub (add_le_add (add_le_add
    (neg_le_neg (mul_le_of_le_one_left i.2.le ((div_le_one i.1).mpr l)))
    (le_mul_of_one_le_left j.2.le ((one_le_div j.1).mpr m)))
    (le_mul_of_one_le_left k.2.le ((one_le_div k.1).mpr n)))
    (mul_le_of_le_one_left s.2.le ((div_le_one s.1).mpr r)))
  refine ⟨w,vp,wp,fun t => ordered_rescale h ?_ t⟩
  intro x
  fin_cases x
  · exact ⟨_,div_pos vp hu,(div_mul_cancel₀ _ hu.ne').symm,(mul_zero _).symm⟩
  · exact ⟨_,div_pos a i.1,(div_mul_cancel₀ _ i.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos (j.1.trans_le m) j.1,(div_mul_cancel₀ _ j.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos (k.1.trans_le n) k.1,(div_mul_cancel₀ _ k.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos d s.1,(div_mul_cancel₀ _ s.1.ne').symm,rfl⟩
  exact ⟨_,div_pos wp hz,(mul_zero _).symm,(div_mul_cancel₀ _ hz.ne').symm⟩

private theorem final_order {f g : Fin 6 → ℝ × ℝ}
    (seg : ∀ t : Time, Ordered (blend t f g)) : Ordered g := by
  have e : blend 1 f g = g := by funext i; simp [blend, mix]
  exact e ▸ seg 1

theorem ordered_hex {u z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) : TrefoilHexagon (hex u z) := by
  obtain ⟨V,D⟩ := standard_totals
  let v : Data := (min u.1 standardV.1,max u.2.1 standardV.2.1,
    max u.2.2.1 standardV.2.2.1,min u.2.2.2 standardV.2.2.2)
  have l := positive hu hz h
  have r := positive V D standard_order
  have a : 0 < v.1 := lt_min l.1.1 r.1.1
  have b : 0 < v.2.2.2 := lt_min l.2.2.2.1 r.2.2.2.1
  obtain ⟨w,p,q,f⟩ := adjust (v := v) hu hz h a b
    (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) (min_le_left _ _)
  obtain ⟨y,_,s,g⟩ := adjust (v := v) V D standard_order a b
    (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) (min_le_right _ _)
  have row (v d e : Data) (i : Fin 6) : (cols v d i).1 = (cols v e i).1 := by
    fin_cases i <;> simp [cols]
  have vertical := ordered_vertical (final_order f) (final_order g) (row _ _ _)
  exact (transfer hu hz p q f).mp ((transfer p q p s vertical).mp
    ((transfer V D p s g).mpr standard_trefoil))

end Chamber

end
end Tame.Lift

/-!
# Column order near a triangle crossing

Use the frame A, U, W, Z and negate the coefficients of U and A. At the
crossing only the first two columns have vanishing determinant. For a
nearby configuration that determinant is exactly the signed U coefficient
of D.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

/-- Signed coefficients in the order U, Z, W, A. -/
abbrev Coeff := ℝ × ℝ × ℝ × ℝ

def cols (v d : Coeff) : Fin 6 → ℝ × ℝ :=
  ![(1,0), (v.1,d.1), (v.2.1,d.2.1), (v.2.2.1,d.2.2.1),
    (v.2.2.2,d.2.2.2), (0,1)]

def nomD (a z w : ℝ) : Coeff := (0,z,w,a)

def tailPos (v : Coeff) : Prop :=
  0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2

def markerCore (v d : Coeff) : Prop :=
  tailPos v ∧ tailPos d ∧ v.2.1*d.2.2.1 > v.2.2.1*d.2.1 ∧
    v.2.2.1*d.2.2.2 > v.2.2.2*d.2.2.1

def markerReady (v d : Coeff) : Prop :=
  markerCore v d ∧ 0 < v.1 ∧ v.1*d.2.1 > d.1*v.2.1

theorem core_open : IsOpen {p : Coeff × Coeff | markerCore p.1 p.2} := by
  simp only [markerCore, tailPos, gt_iff_lt, Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

theorem ready_open : IsOpen {p : Coeff × Coeff | markerReady p.1 p.2} := by
  simp only [markerReady, gt_iff_lt, Set.ofPred_and]
  exact core_open.inter (by
    repeat' first | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop)

theorem ready_of_height {v d : Coeff} (core : markerCore v d)
    (pos : 0 < v.1) (zero : d.1 = 0) : markerReady v d := by
  exact ⟨core,pos,by simpa [zero] using mul_pos pos core.2.1.1⟩

/-- In the positive quadrant it suffices to check successive slopes.
The two axis columns require only positivity of the coordinates. -/
theorem direct_order {v d : Coeff} (ready : markerReady v d) (dp : 0 < d.1) :
    Model.Ordered (cols v d) := by
  obtain ⟨⟨⟨vz,vw,va⟩,⟨dz,dw,da⟩,zw,wa⟩,u,uz⟩ := ready
  exact Model.ordered_between_axes one_pos rfl u dp vz dz vw dw va da rfl one_pos
    uz ((mul_comm _ _).trans_lt zw) ((mul_comm _ _).trans_lt wa)

end
end Tame.Triangle

/-!
# From signed coefficients to an affine trefoil

With the frame parameter zero and both row factors one, the two
coefficient rows directly recover the model coordinates. No station
inequalities or uniform bounds on the angles are needed.
-/
namespace Tame.Triangle
open Model Lift
noncomputable section

/-- The two negative coefficients correspond to the split starting points. -/
def point (A U W Z : Space) (r : Coeff) :=
  (-r.1) • U + r.2.1 • Z + r.2.2.1 • W - r.2.2.2 • A

def Normal (r : Coeff) : Prop := -r.1 + r.2.1 + r.2.2.1 - r.2.2.2 = 1

variable {v d : Coeff} {A U V W Z D : Space}

theorem frameMap_coordinates (A U W Z : Space) (hv : Normal v) :
    frameMap A U W Z 0 (toSpace (Chamber.decode v)) = point A U W Z v := by
  have h : Chamber.total v = 1 := hv
  obtain ⟨u,z,w,a⟩ := Chamber.decode_row v (by rw [h]; exact one_ne_zero)
  simp only [h, div_one, mul_one] at u z w a
  have e := frameMap_relative A U W Z 0 (toSpace (Chamber.decode v)) 0
  simp only [sub_zero,zero_mul,zero_add,one_mul] at e
  rw [e]
  simp [toSpace, ← u, ← w, ← a]
  rw [← z,point,neg_smul]

/-- The same affine frame transports the minor signs and the trefoil. -/
theorem coefficient_frame {P : Fin 6 → Space}
    (span : Submodule.span ℝ {P 1-P 0,P 3-P 0,P 4-P 0} = ⊤)
    (hv : Normal v) (hd : Normal d) (order : Model.Ordered (cols v d))
    (red : P 2 = point (P 0) (P 1) (P 3) (P 4) v)
    (blue : P 5 = point (P 0) (P 1) (P 3) (P 4) d) :
    ∃ E : Space ≃ᵃ[ℝ] Space, E ∘ Chamber.hex v d = P ∧
      0 < Chamber.total v ∧ 0 < Chamber.total d ∧ Ordered (Chamber.cols v d) := by
  have a : Chamber.total v = 1 := hv
  have b : Chamber.total d = 1 := hd
  have bij := (frameMap_bijective_iff (P 0) (P 1) (P 3) (P 4) 0).mpr span
  refine ⟨AffineEquiv.ofBijective bij, funext (frame_image P
      ((frameMap_coordinates _ _ _ _ hv).trans red.symm)
      ((frameMap_coordinates _ _ _ _ hd).trans blue.symm)),
    a.symm ▸ one_pos,b.symm ▸ one_pos,?_⟩
  simpa only [Chamber.cols,a,b,cols] using order

theorem coefficient_certificate (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hv : Normal v) (hd : Normal d) (order : Model.Ordered (cols v d))
    (red : V = point A U W Z v) (blue : D = point A U W Z d) :
    Minor.Certified ![A,U,V,W,Z,D] := by
  obtain ⟨E,eq,vp,dp,ord⟩ := coefficient_frame (P := ![A,U,V,W,Z,D]) span hv hd order red blue
  rw [← eq]
  rw [Chamber.cols_decode vp.ne' dp.ne'] at ord
  exact (ordered_certificate (one_div_pos.mpr vp) (one_div_pos.mpr dp) ord).affine E

end
end Tame.Triangle
end

/-! ## Intrexagon.Projective -/
section

/-! # Recovering the strict signed test from the projective camera -/
namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section

abbrev Hom := (ℝ × Space) →ₗ[ℝ] Row

def recenter (P : Space) : Row →ₗ[ℝ] (ℝ × Space) :=
  (homogenize (AffineEquiv.vaddConst ℝ P).symm).comp decode

theorem recenter_row (P x : Space) : recenter P (affineRow x) = (1,x-P) := by
  rw [recenter,LinearMap.comp_apply,decode_row,homogeneous]
  rfl

/-- Recover the ordinary test directly at the chosen origin, in any slot.
Translation uses the same homogeneous map as affine invariance. -/
theorem Test.projective {R : Rows} {v : Fin 6 → Space} (h : Test R) (P : Space)
    (F : Hom) (w : Fin 6 → ℝ) (pos : ∀ i, 0 < w i)
    (e : ∀ i, R i = F (w i,w i • (v i-P))) : Certified v := by
  refine Or.inl (h.pull (F.comp (recenter P)) w pos ?_)
  intro i
  simp only [e i,ordinary,Function.comp_apply,LinearMap.comp_apply,recenter_row,← map_smul,
    Prod.smul_mk,smul_eq_mul,mul_one]

end
end Tame.Minor
end

/-! ## Intrexagon.Cone -/
section

/-!
# The two affine relations give a trefoil

Use the nonzero minor of A, B, C, D as the frame. Decoding the two
ordinary rows gives the barycentric relations for X and P directly.
-/
namespace Tame.Minor
open Triangle
noncomputable section
variable {v : Fin 6 → Space}

private theorem Test.frame_span (u : Test (ordinary v)) :
    Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤ := by
  let M := Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0}
  have b : v 1-v 0 ∈ M := Submodule.subset_span (by simp)
  have c : v 3-v 0 ∈ M := Submodule.subset_span (by simp)
  have d : v 4-v 0 ∈ M := Submodule.subset_span (by simp)
  apply top_unique
  intro X _
  let R := ordinary v
  have ne : base ![R 0,R 0,R 0,R 1,R 3,R 4] ≠ 0 := right_ne_zero_of_mul u.L.ne'
  obtain ⟨a,i,j,k,rep⟩ := coords ne (affineRow (X+v 0))
  have img := congrArg (recenter (v 0)) rep
  simp only [map_add,map_smul] at img
  simp [R,ordinary,recenter_row] at img
  rw [img.2]
  exact M.add_mem (M.add_mem (M.smul_mem _ b) (M.smul_mem _ c)) (M.smul_mem _ d)

theorem Test.trefoil (u : Test (ordinary v)) : TrefoilHexagon v := by
  obtain ⟨x,z,w,a,e,f,h,l,rel,px,pz,pw,pa,pe,pf,ph,pl,xz,zw,wa⟩ := u.relations
  have read {i : Fin 6} {x z w a : ℝ}
      (e : ordinary v i = (-x) • ordinary v 1 + z • ordinary v 4 + w • ordinary v 3 - a • ordinary v 0) :
      Normal (x,z,w,a) ∧ v i = point (v 0) (v 1) (v 3) (v 4) (x,z,w,a) := by
    have r := congrArg decode e
    simp only [ordinary,Function.comp_apply,map_add,map_sub,map_smul,decode_row,Prod.smul_mk,
      Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul,mul_one,Prod.mk.injEq] at r
    exact ⟨r.1.symm,r.2⟩
  obtain ⟨hv,red⟩ := read rel.1
  obtain ⟨hd,blue⟩ := read rel.2
  have ord : Model.Ordered (cols (x,z,w,a) (e,f,h,l)) :=
    direct_order ⟨⟨⟨pz,pw,pa⟩,⟨pf,ph,pl⟩,sub_pos.mp zw,sub_pos.mp wa⟩,
      px,(mul_comm e z).trans_lt (sub_pos.mp xz)⟩ pe
  obtain ⟨E,eq,vp,dp,o⟩ := coefficient_frame (P := v) u.frame_span hv hd ord red blue
  rw [← eq]
  exact (Lift.Chamber.ordered_hex vp dp o).affine E

end
end Tame.Minor
end

/-! ## Intrexagon.Grid -/
section

/-!
# Uniform parameter grids

Once any witness exists, every sufficiently fine uniform parameter grid
contains a witness on the curve itself. No parametrization by length is used.
-/
namespace Tame
open Filter Topology Set
noncomputable section
variable {K : Knot} {n : ℕ}

def GridWitness (K : Knot) (n : ℕ) : Prop :=
  ∃ j : Fin 6 → Fin n, StrictMono j ∧
    TrefoilHexagon (fun i => K.curve ((j i).val / (n : ℝ)))

theorem GridWitness.inscribed (h : GridWitness K n) : HasTrefoilHexagon K := by
  obtain ⟨j,s,t⟩ := h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (j 0).pos
  refine ⟨fun i => (j i).val / (n : ℝ),?_,?_,t⟩
  · intro i k hik
    apply (div_lt_div_iff_of_pos_right hn).mpr
    exact_mod_cast Fin.lt_def.mp (s hik)
  · intro i
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_lt_one hn).mpr (by exact_mod_cast (j i).isLt)⟩

/-- Rounding the six parameters preserves every open condition at the
given configuration, including embeddedness with fixed knot type and the
strict signs of the minors. -/
theorem grids_of_stable {P : (Fin 6 → Space) → Prop} {t : Fin 6 → ℝ}
    (s : StrictMono t) (mem : ∀ i, t i ∈ Ico 0 1)
    (stable : ∀ᶠ v in 𝓝 (K.curve ∘ t), P v) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin 6 → Fin n, StrictMono j ∧
      P (fun i => K.curve ((j i).val / (n : ℝ))) := by
  let k (n : ℕ) (i : Fin 6) := ⌊t i * (n : ℝ)⌋₊
  let u (n : ℕ) (i : Fin 6) : ℝ := k n i / (n : ℝ)
  have cv (i) : Tendsto (fun n => u n i) atTop (𝓝 (t i)) :=
    (tendsto_nat_floor_mul_div_atTop (mem i).1).comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n => K.curve ∘ u n) atTop (𝓝 (K.curve ∘ t)) :=
    tendsto_pi_nhds.mpr fun i => (K.continuous.tendsto _).comp (cv i)
  have ord : ∀ᶠ n : ℕ in atTop, StrictMono (u n) := by
    simp only [Fin.strictMono_iff_lt_succ]
    exact eventually_all.mpr fun i =>
      (cv i.castSucc).eventually_lt (cv i.succ) (s Fin.castSucc_lt_succ)
  filter_upwards [eventually_gt_atTop (0 : ℕ),ord,lim.eventually stable] with n hn so hit
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have ok (i) : k n i < n :=
    (Nat.floor_lt (mul_nonneg (mem i).1 pn.le)).mpr (by simpa using mul_lt_mul_of_pos_right (mem i).2 pn)
  refine ⟨fun i => ⟨k n i,ok i⟩,?_,hit⟩
  intro i j ij
  apply Fin.lt_def.mpr
  change k n i < k n j
  exact_mod_cast ((div_lt_div_iff_of_pos_right pn).mp (so ij))

theorem HasTrefoilHexagon.grids (h : HasTrefoilHexagon K) :
    ∀ᶠ n : ℕ in atTop, GridWitness K n := by
  obtain ⟨t,s,mem,tre⟩ := h
  exact grids_of_stable s mem tre.stable

theorem HasTrefoilHexagon.dyadic (h : HasTrefoilHexagon K) :
    ∀ᶠ m : ℕ in atTop, GridWitness K (2^m) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually h.grids

end
end Tame
end

/-! ## Intrexagon.Certificate -/
section

/-!
# A finite test for marked points on a knot

The two orders are the original one and the one beginning one vertex
later. Each test uses only signed real determinants. A strictly certified
witness gives strictly certified grid witnesses at all sufficiently fine
resolutions.
-/

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section

def CertifiedGrid (K : Knot) (n : ℕ) : Prop :=
  ∃ j : Fin 6 → Fin n, StrictMono j ∧
    Certified (fun i => K.curve ((j i).val / (n : ℝ)))

variable {v : Fin 6 → Space} {K : Knot} {n : ℕ}

theorem rotate (h : TrefoilHexagon v) (k : Fin 6) : TrefoilHexagon (shift v k) := by
  obtain ⟨emb,m,iso⟩ := h
  refine ⟨?_,m,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ e
    have same : polygonMap v (i+k,s) = polygonMap v (j+k,t) := by
      simpa [polygonMap,shift,add_right_comm] using e
    have eq := emb same
    exact Prod.ext (add_right_cancel (show i+k=j+k from congrArg Prod.fst eq))
      (show s=t from congrArg Prod.snd eq)
  · unfold shift
    rwa [polygon_range_rotate]

theorem Certified.trefoil (h : Certified v) : TrefoilHexagon v := by
  rcases h with a|a
  · exact a.trefoil
  have b := Tame.Minor.rotate (a.trefoil) (-1)
  have rev : shift (shift v 1) (-1) = v := by
    funext i
    simp [shift, add_assoc]
  rwa [rev] at b

theorem HasCertificate.inscribed (h : HasCertificate K) : HasTrefoilHexagon K := by
  obtain ⟨t,s,m,c⟩ := h
  exact ⟨t,s,m,c.trefoil⟩

theorem HasCertificate.grids (h : HasCertificate K) :
    ∀ᶠ n : ℕ in atTop, CertifiedGrid K n := by
  obtain ⟨t,s,mem,tre⟩ := h
  exact grids_of_stable s mem tre.stable

theorem HasCertificate.dyadic (h : HasCertificate K) :
    ∀ᶠ m : ℕ in atTop, CertifiedGrid K (2^m) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually h.grids

end
end Tame.Minor
end

end
