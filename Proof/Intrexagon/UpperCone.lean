module

public import Intrexagon.InteriorCone
public import Intrexagon.OuterWitnesses

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {D B V : Set ℝ} {u v : Z} {H : Set Z}

open Engulf

theorem thin_point (u : Z) : Graph.Thin {u} := by
  refine ⟨fun _ => {u},fun _ => ⟨isCompact_singleton,isTotallyDisconnected_singleton⟩,?_⟩
  exact subset_iUnion (fun _ : ℕ => {u}) 0

def belowWing (f : ℝ → Strip) (L l r R z : ℝ) :=
  (Icc L l ∪ Icc r R) ∩ (fun i => (f i).1) ⁻¹' Iic z

theorem PairFrame.below_compact (h : PairFrame f L l r R) (z : ℝ) :
    IsCompact (Tip.shadow f (belowWing f L l r R z)) := by
  have c := h.cont.mono h.exterior
  have k : IsCompact (Icc L l ∪ Icc r R) := isCompact_Icc.union isCompact_Icc
  have v : IsCompact (belowWing f L l r R z) :=
    k.of_isClosed_subset (c.fst.preimage_isClosed_of_isClosed k.isClosed isClosed_Iic) inter_subset_left
  exact v.image_of_continuousOn (c.snd.mono inter_subset_left)

def upperContacts (f : ℝ → Strip) (L l r R : ℝ) :=
  ({(f l).2} ∪ {(f r).2}) ∪ ErrorFootprint f (Ioo l r) (wings L l r R)

theorem upperContacts.mem (m : i ∈ Ioo l r) (p : z < (f i).1)
    (a : (f i).2 ∈ Tip.shadow f (belowWing f L l r R z)) :
    (f i).2 ∈ upperContacts f L l r R := by
  obtain ⟨j,⟨mj,k⟩,e⟩ := a
  have y : (f j).1 < (f i).1 := lt_of_le_of_lt k p
  have b : j ∈ wings L l r R → (f i).2 ∈ upperContacts f L l r R :=
    fun n => .inr ⟨i,⟨m,j,n,y,e.symm⟩,rfl⟩
  rcases mj with h|h
  · rcases h.2.eq_or_lt with rfl|v
    · exact .inl (.inl e.symm)
    exact b (.inl ⟨h.1,v⟩)
  rcases h.1.eq_or_lt with rfl|v
  · exact .inl (.inr e.symm)
  exact b (.inr ⟨v,h.2⟩)

theorem JointData.cone_side (h : JointData J K p L l t r R b f) {O : Set Z}
    (mi : i ∈ Ioo l r) (e : (f i).2 = u) (wi : z < (f i).1)
    (base : u ∈ Tip.shadow f (belowWing f L l r R z)) (out : u ∉ O)
    (sep' : Separates H O u) (op : IsOpen O) (subO : O ⊆ H)
    (near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H) :
    ∃ U, Side U u ∧ Graph.Thin (upperContacts f L l r R) ∧
      (∀ᶠ v in 𝓝 u, v ∈ Tip.shadow f (belowWing f L l r R z) → v ∉ O → v ∈ closure U) ∧
      (∀ x ∈ visits f (Icc L R) u, (∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∉ H) →
        ∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∈ U) ∧
      ∀ᶠ j in 𝓝 i, j ∈ Ioo l r ∧ z < (f j).1 ∧ (f j).2 ∉ U ∧
        ((f j).2 ∈ closure U → (f j).2 ∈ upperContacts f L l r R) := by
  let k := h.frame.pieces
  have ci := (k.cont i (k.first mi)).continuousAt
    (mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first)
  obtain ⟨ρ,q,sep⟩ := sep'
  obtain ⟨D,cd,ds,dh,wit⟩ := Graph.exterior_witnesses k.cont.snd H u q
  let A₀ := (Tip.shadow f (belowWing f L l r R z) ∩ closedBall u ρ) \ O
  let A := A₀ ∪ D
  have ca : IsCompact A := (((h.frame.below_compact z).inter (isCompact_closedBall u ρ)).inter_right
    op.isClosed_compl).union cd
  have ma : u ∈ A₀ := ⟨⟨base,mem_closedBall_self q.le⟩,out⟩
  have trim : ∀ v ∈ A, v ∈ H → v ∈ A₀ := by
    rintro v (m|m) y
    · exact m
    rwa [dh _ m y]
  have nb : ∀ᶠ j in 𝓝 i, j ∈ Ioo l r ∧ z < (f j).1 ∧ (f j).2 ∈ H ∧
      (f j).2 ∈ closedBall u ρ := by
    filter_upwards [isOpen_Ioo.mem_nhds mi,ci.fst.eventually (lt_mem_nhds wi),near,
      ci.snd.eventually (show closedBall u ρ ∈ 𝓝 (f i).2 by rw [e]; exact closedBall_mem_nhds _ q)]
      with j m l y a using ⟨m,l,y,a⟩
  obtain ⟨d,v,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  let B := Tip.shadow f (closedBall i d)
  have sub : closedBall i d ⊆ Icc L R := fun _ x => k.first (s x).1
  have cb : IsCompact B := (isCompact_closedBall _ _).image_of_continuousOn (k.cont.snd.mono sub)
  have mb : u ∈ B := ⟨i,mem_closedBall_self v.le,e⟩
  have bh : B ⊆ H := by rintro _ ⟨j,m,rfl⟩; exact (s m).2.2.1
  obtain ⟨U,side,inc,dis,bnd,openU⟩ := sep A B ca cb (Or.inl ma) mb
    (union_subset (fun _ t => t.1.2) ds)
    (by rintro _ ⟨j,m,rfl⟩; exact (s m).2.2.2)
    (disjoint_left.mpr fun _ m y => (trim _ m (subO y)).2 y) bh
  refine ⟨U,side,thin_join (thin_join (thin_point _) (thin_point _)) h.weak.small,?_,?_,?_⟩
  · filter_upwards [closedBall_mem_nhds u q] with y m a o using inc (.inl ⟨⟨a,m⟩,o⟩)
  · intro x mx l0
    exact (wit x mx.1 mx.2 l0).mono fun _ m => openU ⟨.inr m.1,fun y => m.2 (bh y)⟩
  filter_upwards [closedBall_mem_nhds i v] with x m
  have y : (f x).2 ∈ B := ⟨x,m,rfl⟩
  exact ⟨(s m).1,(s m).2.1,disjoint_left.mp dis y,fun c =>
    upperContacts.mem (s m).1 (s m).2.1 (trim _ (bnd ⟨y,c⟩) (bh y)).1.1⟩

theorem JointData.rim (h : JointData J K p L l t r R b f)
    (p : (f b).1 < z) (guard : Shield f (wings L l r R) (f b).2 z H) :
    (f b).2 ∉ interior H := by
  intro e
  have v := (h.frame.joints b h.mark).2
  have b0 : ContinuousWithinAt f (wings L l r R) b :=
    (h.frame.cont b h.joint.mem).mono h.frame.pieces.last
  have : NeBot (𝓝[wings L l r R] b) := mem_closure_iff_nhdsWithin_neBot.mp v
  obtain ⟨i,m,a,c,d⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (s := wings L l r R) (a := b))).and ((b0.fst.eventually (gt_mem_nhds p)).and
      ((b0.snd.eventually guard).and (b0.snd.eventually (isOpen_interior.eventually_mem e))))).exists
  exact c _ m a.le rfl d

theorem JointData.upper_cone (h : JointData J K p L l t r R b f)
    (p : (f b).1 < z) (mi : i ∈ Ioo l r) (e : (f i).2 = (f b).2) (hi : z < (f i).1)
    (cv : Convex ℝ H) (big : (interior H).Nonempty)
    (guard : Shield f (wings L l r R) (f b).2 z H)
    (near : ∀ᶠ j in 𝓝[Icc L R] i, (f j).2 ∈ H) :
    ∃ V ∈ 𝓝 i, CanLiftOff f (Icc L R) (wings L l r R) V (f b).2 z := by
  let u := (f b).2
  have k := h.frame.pieces
  have n : Icc L R ∈ 𝓝 i := mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first
  rw [nhdsWithin_eq_nhds.mpr n] at near
  have w := closed_wings (h.frame.joints _ h.mark).2
  obtain ⟨U,side,small,inc,_,edge⟩ := h.cone_side mi e hi ⟨b,⟨w,p.le⟩,rfl⟩ (h.rim p guard)
    (tight_hull_side cv big u) isOpen_interior interior_subset near
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr edge))
  refine ⟨V,v,cl,U,_,side,small,?_,?_⟩
  · intro j m l
    have c := k.cont j m.1
    rw [← m.2] at guard inc
    filter_upwards [c.snd.eventually guard,c.fst.eventually (gt_mem_nhds l),
      c.snd.eventually inc] with x y a n w
    exact n ⟨x,⟨closed_wings (subset_closure w),a.le⟩,rfl⟩ (y x w a.le rfl)
  intro j _ m
  exact ⟨(sub m).self_of_nhds.2.1,
    ((sub m).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.2.2⟩

end
end Tame.Level

end
