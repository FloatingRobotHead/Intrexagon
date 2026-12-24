module

public import SweepFiber
public import SweepRequest
public import SweepOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

open Sweep

theorem Persistent.force_alternating (h : Persistent A E rev x y t)
    (seam : A.Seamed) (splice : A.Spliced)
    (bounds : A.SweepRestrict E rev m n k) (rows : A.SweepRecords E rev m n k) :
    Blocked A E rev t y m n k := by
  by_contra safe
  let D := A.test m n k
  let T₀ (b : D.B) := dist (point K rev t) (b.val 2)
  have c : Continuous T₀ := continuous_const.dist
    ((continuous_apply _).comp continuous_subtype_val)
  have acc (z : D.S) (i : Bool) (e : A.hitPoint i z = point K rev t) :
      |A.mark z i - T₀ (D.base z)| < (A.R 0).σ / 4 := by
    unfold T₀
    rw [← e]
    exact A.sweep_distance z i
  let : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  obtain ⟨U,oU,ok⟩ := whole_fiber D.base_cont (good_open A E rev t y T₀ c)
  have incl (w : D.S) (hw : D.base w ∈ connectedComponent (A.b (cell m n k)))
      (pw : A.hitPoint rev w = point K rev t) :
      D.base w ∈ U ∧ |A.mark w rev - T₀ (D.base w)| < (A.R 0).σ / 4 := by
    exact ⟨(ok _).mpr (h.at_fiber splice bounds T₀ acc safe w hw pw),acc w rev pw⟩
  let C := connectedComponent (A.b (cell m n k))
  have compact : IsCompact {z : D.S | D.base z ∈ C} :=
    (isClosed_connectedComponent.preimage D.base_cont).isCompact
  have cm : Continuous (fun z : D.S => A.mark z rev) :=
    (D.value_cont rev).comp continuous_subtype_val
  obtain ⟨r,T,marker,ct,above,out,near⟩ := threshold compact
    (A.hitPoint_cont rev m n k) (point_cont K rev) D.base_cont cm c oU h.positive
    (δ := (A.R 0).σ/4) incl (lastStation K + 1)
  obtain ⟨z,hz,b,X,Y,d,lt,ax,hit,left,right⟩ := h.arm.sweep_at seam
    ⟨h.interior.1.trans marker.1.1,marker.1.2⟩ marker.2 (fun v s => T v - s)
    ((ct.comp continuous_fst).sub continuous_snd)
  let v := D.base z
  have reg : D.Regular := (A.control.marked _).reg
  have univ : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  have signed := rows z hz ax lt hit
  have before (e : b = rev) : A.mark z rev < A.mark z (!rev) := e ▸ lt
  have after (e : b ≠ rev) : A.mark z (!rev) < A.mark z rev := by
    have flip : b = (!rev) := (Bool.not_eq.mpr e.symm).symm
    rwa [flip,Bool.not_not] at lt
  have win (i : v ∈ U) : good A E rev t y T₀ z := (ok _).mp i z rfl
  refine order_impossible (T := T v) (d := d)
    (blueMinus := D.side E.H E.d z.val (sweepAxis rev) (-1)) A.control.pos.2.1
    (A.sweep_gap z rev)
    (above v) ?_ win ?_ (D.sweep_red univ z hz reg ax hit) ?_ ?_ ?_ ?_
  · intro hn
    have bound (i : Bool) : A.mark z i < T v :=
      ((D.stationOf i z).property.2.trans_lt (lt_add_one _)).trans_le (out v hn)
    exact ⟨bound _,bound _⟩
  · rcases h.split_hit marker.1 z hz with ⟨loc,sign⟩ | ⟨loc,neg⟩
    · exact .inl ⟨left loc,fun pos => near z hz (sign pos)⟩
    exact .inr ⟨union_subset_union_right _
      (image_mono (Icc_subset_Icc marker.1.1.le le_rfl)) loc,right loc,neg⟩
  · intro hr hd e
    obtain ⟨_,i,j,row⟩ := (signed hr).1 hd (by
      rw [e]
      split
      · exact sub_le_sub_left (before ‹_›).le _
      · exact sub_le_sub_left (after ‹_›).le _)
    exact row.sweep_side
  · intro hr hd
    obtain ⟨eq,i,j,row⟩ := (signed hr).2.1 hd
    exact ⟨before eq,by simpa only [neg_neg] using row.sweep_side⟩
  · exact fun l hr e => (signed hr).2.2 e fun eq => lt_asymm l (before eq)
  intro nn zero
  constructor
  · intro hd
    exact D.sweep_vert univ z hz reg ax hit zero (s := 1) (.inl rfl) (by rw [one_mul]; exact hd) nn
  intro hd
  simpa only [neg_neg] using D.sweep_vert univ z hz reg ax hit zero (s := -1) (.inr rfl)
    (by rw [neg_one_mul]; exact neg_pos.mpr hd) nn

end
end Tame.Ray.Box.Mixed

end
