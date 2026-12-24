module

public import FixedArm
public import FinalSigns
public import SweepRequest
public import HitField
public import SweepThreshold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t r : ℝ} {m n k : ℕ}

theorem FixedArm.place_hit (arm : FixedArm A E rev x y)
    (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    let p := fiveTimes (A.clock6 z) rev
    let a := orientTime rev (p 0)
    let v := orientTime rev (p 1)
    ∃ q : ℝ, point K rev q = A.hitPoint rev z ∧
      (∀ t ∈ Ioo x q, ∃ s ∈ Ioo a v, point K rev s = point K rev t) ∧
      ((q < x ∧ A.hitPoint rev z ∈ A.I ∧ ∀ᶠ u in 𝓝 q, height K E rev u = 0) ∨
       q ∈ Icc x y ∨
       (y < q ∧ A.hitPoint rev z ∈ A.J ∧ ∀ᶠ u in 𝓝 q, height K E rev u = 0)) := by
  let p := fiveTimes (A.clock6 z) rev
  have pt (i) : point K rev (orientTime rev (p i)) = K.curve (A.clock6 z (fiveIdx rev i)) := by
    rw [point,orientTime_twice,curve_fiveTimes]
  obtain ⟨first,_,w,g⟩ := A.pin.ends _ _ hz
  have hi : point K rev (orientTime rev (p 0)) ∈ A.I := by
    rw [pt]; cases rev <;> exact first
  have hj : point K rev (orientTime rev (p 2)) ∈ A.J := by
    rw [pt]; cases rev
    · exact w
    · exact g
  obtain ⟨lo,up,len⟩ := oriented_turn (ArmTurn.of_order (fiveTimes_order (A.clock_order z) rev))
  obtain ⟨j,sx,_,front,rear⟩ := arm.enclose hi hj (lo.trans up) len
  let q := orientTime rev (p 1) + (j:ℝ)
  have eq : point K rev q = A.hitPoint rev z := by
    exact (curve_shift K rev _ _).trans ((pt 1).trans (by cases rev <;> rfl))
  have hq : orientTime rev (p 0) + j < q := add_lt_add_left lo _
  have qh : q < orientTime rev (p 2) + j := add_lt_add_left up _
  have zero {u : ℝ} (hu : point K rev u ∈ A.P) : height K E rev u = 0 := by
    rw [E.plane] at hu
    exact sub_eq_zero.mpr hu
  refine ⟨q,eq,?_,?_⟩
  · intro t ht
    refine ⟨t-j,⟨(lt_sub_iff_add_lt.mpr (sx.trans_lt ht.1)),
      sub_lt_iff_lt_add.mpr ht.2⟩,?_⟩
    exact (curve_shift K rev (t-j) j).symm.trans (congrArg (point K rev) (sub_add_cancel _ _))
  rcases lt_or_ge q x with h|h
  · refine Or.inl ⟨h,eq ▸ (show point K rev q ∈ A.I from front q ⟨hq.le,h.le⟩),?_⟩
    filter_upwards [lt_mem_nhds hq,gt_mem_nhds h] with u l u'
      using zero (A.pin.left.on_plane (front u ⟨l.le,u'.le⟩))
  rcases le_or_gt q y with p|p
  · exact Or.inr (Or.inl ⟨h,p⟩)
  refine Or.inr (Or.inr ⟨p,eq ▸ (show point K rev q ∈ A.J from rear q ⟨p.le,qh.le⟩),?_⟩)
  filter_upwards [lt_mem_nhds p,gt_mem_nhds qh] with u l u'
    using zero (A.pin.right.on_plane (rear u ⟨l.le,u'.le⟩))

theorem FixedArm.common_hit (arm : FixedArm A E rev x y) (hr : r ∈ Ioo x y)
    {p : Space} (left : p ∈ A.I ∪ point K rev '' Icc x r)
    (right : p ∈ A.J ∪ point K rev '' Icc r y) : p = point K rev r := by
  rcases left with hi|⟨u,hu,rfl⟩
  · rcases right with hj|⟨v,hv,rfl⟩
    · exact False.elim <| A.pin.left.outside A.pin.right arm.distinct hi hj
    rcases hv.2.eq_or_lt with e|e
    · subst v
      exact False.elim <| A.pin.left.outside A.pin.right arm.distinct hi arm.last
    exact False.elim <| (arm.outside v ⟨hr.1.trans_le hv.1,e⟩).1 hi
  rcases right with hj|⟨v,hv,eq⟩
  · rcases hu.1.eq_or_lt with e|e
    · subst u
      exact False.elim <| A.pin.left.outside A.pin.right arm.distinct arm.first hj
    exact False.elim <| (arm.outside u ⟨e,hu.2.trans_lt hr.2⟩).2 hj
  have e : v = u := arm.injective ⟨hr.1.le.trans hv.1,hv.2⟩ ⟨hu.1,hu.2.trans hr.2.le⟩ eq
  have ur : u = r := le_antisymm hu.2 (hv.1.trans_eq e)
  exact congrArg _ ur

theorem FixedArm.separate_hits (arm : FixedArm A E rev x y) (hr : r ∈ Ioo x y)
    (pos : 0 < height K E rev r) :
    ∃ g : Space → ℝ, Continuous g ∧
      (∀ p ∈ A.I ∪ point K rev '' Icc x r, p ∈ A.P → g p = 0) ∧
      (∀ p ∈ A.J ∪ point K rev '' Icc r y, p ∈ A.P → g p = 1) := by
  have hp := listed_closed A.pin.listed
  have ci := ((A.pin.left.isClosed hp).union
    (isCompact_Icc (a := x) (b := r) |>.image (point_cont K rev)).isClosed).inter hp
  have cj := ((A.pin.right.isClosed hp).union
    (isCompact_Icc (a := r) (b := y) |>.image (point_cont K rev)).isClosed).inter hp
  have sep : Disjoint ((A.I ∪ point K rev '' Icc x r) ∩ A.P)
      ((A.J ∪ point K rev '' Icc r y) ∩ A.P) := by
    apply disjoint_left.mpr
    rintro p ⟨left,on⟩ ⟨right,_⟩
    rw [arm.common_hit hr left right,E.plane] at on
    exact pos.ne' (sub_eq_zero.mpr on)
  obtain ⟨g,lo,hi,_⟩ := exists_continuous_zero_one_of_isClosed ci cj sep
  exact ⟨g,g.continuous,fun _ h k => lo ⟨h,k⟩,fun _ h k => hi ⟨h,k⟩⟩

theorem FixedArm.sweep_at (arm : FixedArm A E rev x y)
    (seam : A.Seamed) (hr : r ∈ Ioo x y) (pos : 0 < height K E rev r)
    (F : (A.test m n k).B → ℝ → ℝ) (cont : Continuous F.uncurry) :
    ∃ z : (A.test m n k).S, (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) ∧
    ∃ (b : Bool) (X Y d : ℝ), A.mark z b < A.mark z (!b) ∧
      ConeTest.NearAxis ((A.test m n k).unsigned z.val) b X Y ∧
      (A.test m n k).sweepHit E z rev X Y (F ((A.test m n k).base z) (A.mark z (!rev))) d ∧
      (A.hitPoint rev z ∈ A.I ∪ point K rev '' Icc x r → d = -1) ∧
      (A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc r y →
        d = F ((A.test m n k).base z) (A.mark z rev)) := by
  obtain ⟨g,cg,left,right⟩ := arm.separate_hits hr pos
  obtain ⟨w,cw,ev⟩ := A.field_on_hits m n k rev (seam m n k) g cg
  let C := connectedComponent (A.b (cell m n k))
  let R (p : ↥C × ConeTest.Station K) := F p.1.val p.2.val
  have cr : Continuous R :=
    cont.comp (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)
  let f (i : Bool) := if i = rev then fun p => w p * (R p + 1) - 1 else R
  have cf (i) : Continuous (f i) := by
    unfold f
    split
    · exact (cw.mul (cr.add continuous_const)).sub continuous_const
    exact cr
  obtain ⟨z,hz,b,X,Y,lt,ax,hit⟩ := A.sweep_request m n k E rev f cf
  have ne : (!rev) ≠ rev := by cases rev <;> decide
  simp only [f,ite_eq_right ne,ite_true,ev z hz] at hit
  have on : A.hitPoint rev z ∈ A.P := ((A.pin.universal _ E).1 z hz).1 _
  refine ⟨z,hz,b,X,Y,_,lt,ax,hit,?_,?_⟩
  · intro a
    rw [show g (K.curve (A.clock6 z (if rev then 5 else 2))) = 0 from left _ a on,
      zero_mul,zero_sub]
  intro a
  rw [show g (K.curve (A.clock6 z (if rev then 5 else 2))) = 1 from right _ a on,
    one_mul,add_sub_cancel_right]
  rfl

theorem FixedArm.after_positive (arm : FixedArm A E rev x y)
    (seam : A.Seamed) (rows : A.SweepRecords E rev m n k)
    (hr : r ∈ Ioo x y) (pos : 0 < height K E rev r) :
    ∀ u ∈ Ioo r y, 0 ≤ height K E rev u := by
  obtain ⟨z,hz,b,X,Y,d,lt,ax,hit,left,right⟩ :=
    arm.sweep_at (m := m) (n := n) (k := k) seam hr pos (fun _ _ => 1) continuous_const
  have split : d = -1 ∨ d = 1 := by
    obtain ⟨q,eq,_,h⟩ := arm.place_hit z hz
    rcases h with a|a|a
    · exact .inl (left (.inl a.2.1))
    · rcases le_total q r with l|l
      · exact .inl (left (.inr ⟨_,⟨a.1,l⟩,eq⟩))
      exact .inr (right (.inr ⟨_,⟨l,a.2⟩,eq⟩))
    exact .inr (right (.inl a.2.1))
  intro u hu
  by_contra! neg
  have cut {a : ℝ} {i j : Fin 6} (row : A.LateRecord E rev a i j z) :
      (0 < a → d = -1) ∧ (a < 0 → d = 1) := by
    have c : LateMixed A E rev a (A.projectFive z rev i j) := row.2.2.2
    have side := arm.cut c hr.1 hu.1 hu.2 pos neg
    rw [A.projectFive_one] at side
    exact ⟨fun ha => left (side.1 ha),fun ha => right (side.2 ha)⟩
  have h := rows z hz ax lt hit one_pos
  rcases split with e|e
  · obtain ⟨_,i,j,row⟩ := h.2.1 (e.trans_lt neg_one_lt_zero)
    exact (by norm_num : (-1 : ℝ) ≠ 1) (e.symm.trans ((cut row).2 neg_one_lt_zero))
  obtain ⟨_,i,j,row⟩ := h.1 (one_pos.trans_eq e.symm) (by simp [e])
  exact (by norm_num : (-1 : ℝ) ≠ 1) (((cut row).1 one_pos).symm.trans e)

structure Persistent (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (x y t : ℝ) : Prop where
  mixed : MixedEnds A E rev
  arm : FixedArm A E rev x y
  interior : t ∈ Ioo x y
  before : ∀ u ∈ Ioo x t, height K E rev u ≤ 0
  after : ∀ u ∈ Ioo t y, 0 ≤ height K E rev u
  positive : ∃ᶠ u in 𝓝 t, u ∈ Ioo t y ∧ 0 < height K E rev u

theorem persistent_of_distinct (A : ScaleArray K L) (seam : A.Seamed)
    (no : ¬ Minor.HasCertificate K) (ne : A.I ≠ A.J) :
    ∃ (E : PlaneEquation A.P) (rev : Bool) (x y t : ℝ), Persistent A E rev x y t := by
  obtain ⟨E,rev,mix⟩ := A.mixed_ends no ne
  obtain ⟨m,ready⟩ := A.ready.exists
  obtain ⟨k,rows,axis⟩ := ((mix.sweep_records no ready 0).and (mix.axis_records no ready 0)).exists
  obtain ⟨b,i,j,z,sg,sep⟩ := A.axis_request m 0 k E
  have recd := (axis b i j z sg sep).2.2.2.2
  obtain ⟨x,y,arm⟩ := FixedArm.of_turn mix recd.first recd.last recd.turn
  let S := Ioo x y ∩ {u | 0 < height K E rev u}
  have b : BddBelow S := ⟨x,fun _ h => h.1.1.le⟩
  have o : IsOpen S := isOpen_Ioo.inter (isOpen_lt (continuous_const (y := (0:ℝ))) arm.gap.cont)
  let t := sInf S
  have near : ∃ᶠ u in 𝓝 t, u ∈ S :=
    mem_closure_iff_frequently.mp (csInf_mem_closure arm.gap.positive.exists b)
  have up : ∃ᶠ u in 𝓝 t, u ∈ Ioo t y ∧ 0 < height K E rev u := by
    refine near.mono fun u hu => ⟨⟨?_,hu.1.2⟩,hu.2⟩
    obtain ⟨v,hv,vu⟩ := (show ∀ᶠ v in 𝓝[<] u, v ∈ S ∧ v < u from
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (o.mem_nhds hu))).and
        (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact (csInf_le b hv).trans_lt vu
  have after (u) (hu : u ∈ Ioo t y) : 0 ≤ height K E rev u := by
    obtain ⟨r,h,ru⟩ := (near.and_eventually (gt_mem_nhds hu.1)).exists
    exact arm.after_positive seam rows h.1 h.2 u ⟨ru,hu.2⟩
  have xt : x < t := by
    obtain ⟨u,m,h⟩ := arm.gap.negative.exists
    exact m.1.trans_le (le_of_not_gt fun l => h.not_ge (after _ ⟨l,m.2⟩))
  obtain ⟨_,⟨a,c⟩,_⟩ := up.exists
  exact ⟨E,rev,x,y,t,mix,arm,⟨xt,a.trans c⟩,fun u hu => le_of_not_gt fun h =>
    hu.2.not_ge (csInf_le b ⟨⟨hu.1,hu.2.trans (a.trans c)⟩,h⟩),after,up⟩

end
end Tame.Ray.Box.Mixed

end
