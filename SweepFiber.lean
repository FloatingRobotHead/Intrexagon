module

public import ArrayEnds
public import SweepWindow
public import SweepThresholdArm
public import SweepSpliceDef
public import SweepBracket
public import SweepDistance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ} {m n k : ℕ}

namespace Sweep

def later (A : ScaleArray K L) (rev : Bool) (t y : ℝ) (z : (A.test m n k).S) : Prop :=
  A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc t y

def good (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (t y : ℝ)
    (T₀ : (A.test m n k).B → ℝ) (z : (A.test m n k).S) : Prop :=
  Window (T₀ ((A.test m n k).base z)) (A.mark z (!rev)) (A.mark z rev)
    (later A rev t y z)
    ((A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1))
    ((A.test m n k).side E.H E.d z.val (sweepAxis rev) 1)
    ((A.test m n k).sweepNonneg E z (!rev))

theorem good_open (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (t y : ℝ) (T₀ : (A.test m n k).B → ℝ) (c : Continuous T₀) :
    IsOpen {z | good A E rev t y T₀ z} := by
  let D := A.test m n k
  have mark (b : Bool) : Continuous (fun z : D.S => A.mark z b) :=
    (D.value_cont b).comp continuous_subtype_val
  have closed (i : Fin 6) (u : ℝ) : IsClosed {z : D.S | D.side E.H E.d z.val i u} :=
    isClosed_closure.preimage ((D.time_cont i).comp continuous_subtype_val)
  have lc : IsClosed {z : D.S | later A rev t y z} :=
    (A.right_closed.union
      (isCompact_Icc.image (point_cont K rev)).isClosed).preimage (A.hitPoint_cont rev m n k)
  have ro : IsOpen {z : D.S | D.sweepNonneg E z (!rev)} := by
    simp only [sweepNonneg,setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
    exact (closed i _).isOpen_compl
  exact window_open (c.comp D.base_cont) (mark (!rev)) (mark rev) lc
    (closed _ _) (closed _ _) ro

structure Alternating (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (t y : ℝ) (p z : (A.test m n k).S) : Prop where
  first : (A.test m n k).base p ∈ connectedComponent (A.b (cell m n k))
  last : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))
  base : (A.test m n k).base p = (A.test m n k).base z
  station : A.mark p (!rev) = A.mark z (!rev)
  fixed : A.hitPoint rev p = point K rev t
  before : A.mark p rev < A.mark p (!rev)
  after : A.mark z (!rev) < A.mark z rev
  distinct : A.hitPoint rev z ≠ point K rev t
  location : later A rev t y z
  positive : (A.test m n k).side E.H E.d p.val (sweepAxis rev) 1
  single : (Access K E (-1) (A.hitPoint (!rev) z) ∧ A.hitPoint rev z ∉ K.activeImage A.P) ∨
    (Access K E 1 (A.hitPoint rev z) ∧ A.hitPoint (!rev) z ∉ K.activeImage A.P)

def Blocked (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (t y : ℝ) (m n k : ℕ) : Prop :=
  ∃ p z : (A.test m n k).S, Alternating A E rev t y p z

end Sweep

open Sweep

theorem Persistent.at_fiber (h : Persistent A E rev x y t) (splice : A.Spliced)
    (bounds : A.SweepRestrict E rev m n k)
    (T₀ : (A.test m n k).B → ℝ)
    (acc : ∀ (z : (A.test m n k).S) (i : Bool), A.hitPoint i z = point K rev t →
      |A.mark z i - T₀ ((A.test m n k).base z)| < (A.R 0).σ / 4)
    (safe : ¬ Blocked A E rev t y m n k)
    (w : (A.test m n k).S)
    (hw : (A.test m n k).base w ∈ connectedComponent (A.b (cell m n k)))
    (pw : A.hitPoint rev w = point K rev t)
    (z : (A.test m n k).S) (ez : (A.test m n k).base z = (A.test m n k).base w) :
    good A E rev t y T₀ z := by
  let D := A.test m n k
  obtain ⟨p,bp,rp,pp,keep⟩ := splice E rev z w ez
  have hp : D.base p ∈ connectedComponent (A.b (cell m n k)) := (bp.trans ez).symm ▸ hw
  have hz : D.base z ∈ connectedComponent (A.b (cell m n k)) := ez.symm ▸ hw
  have fixed := pp.trans pw
  have pos : D.side E.H E.d p.val (sweepAxis rev) 1 := h.positive_side p fixed
  have gp := A.sweep_gap p rev
  rw [rp] at gp
  have pp' := acc p rev fixed
  rw [bp] at pp'
  have hs := A.control.pos.2.1
  have ne : sweepAxis (!rev) ≠ sweepAxis rev := by cases rev <;> decide
  have nonneg (lt : A.mark p rev < A.mark z (!rev)) : D.sweepNonneg E z (!rev) := by
    have nn := bounds.above p hp (lt.trans_eq rp.symm) pos
    rw [sweepNonneg,Bool.not_not] at nn ⊢
    exact fun i hi si => nn i hi ((keep i hi _).mpr si)
  unfold good
  rcases near_order hs pp' gp with ⟨lt,low⟩ | ⟨lt,high⟩
  · exact .inl ⟨low,fun neg =>
      (bounds.below p hp (rp.trans_lt lt) ((keep _ ne _).mpr neg)).1 pos⟩
  refine .inr ⟨high,nonneg lt,?_⟩
  have gz := A.sweep_gap z rev
  rcases (sub_ne_zero.mp (abs_pos.mp (hs.trans_le gz))).lt_or_gt with gt|gt
  · exact .inl gt
  refine .inr (or_iff_not_imp_left.mpr fun later' => ?_)
  have after := not_not.mp later'
  have first := lt.trans_eq rp.symm
  have diff : A.hitPoint rev z ≠ point K rev t := fun e =>
    (near_order hs (acc z rev e) gz).elim (fun q => high.not_gt q.2) (fun q => gt.not_gt q.1)
  refine not_or.mp fun bad => safe ⟨p,z,hp,hz,bp,rp,fixed,first,gt,diff,after,pos,?_⟩
  have closed := listed_closed A.pin.listed
  rcases bad with red|blue
  · refine .inl ⟨(access_hit _ _).mpr red,fun act => ?_⟩
    have none := bounds.below z hz gt red
    exact (active_access (E := E) closed act).elim
      (fun u => none.1 ((access_hit _ _).mp u)) (fun u => none.2 ((access_hit _ _).mp u))
  refine .inr ⟨(access_hit _ _).mpr blue,fun act => ?_⟩
  have nn := nonneg lt
  rw [sweepNonneg,Bool.not_not] at nn
  have no := nn _ ne
  rw [show -Model.orient (sweepAxis (!rev)) = 1 by cases rev <;> simp [sweepAxis,Model.orient]] at no
  exact (active_access (E := E) closed act).elim (fun u => no ((access_hit _ _).mp u))
    (fun u => (bounds.below z hz gt ((access_hit _ _).mp u)).1 blue)

end
end Tame.Ray.Box.Mixed

end
