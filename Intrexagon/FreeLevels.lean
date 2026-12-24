module

public import Intrexagon.Passage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric Topology Filter
noncomputable section
variable {k : ℝ → Strip} {I : Set ℝ} {v : Z}

def Thin (k : ℝ → Strip) (I : Set ℝ) (v : Z) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → (k i).2 = v → (k j).2 = v →
    ∃ w ∈ Ioo i j, (k w).2 ≠ v

theorem Thin.mono {J : Set ℝ} (h : Thin k I v) (s : J ⊆ I) : Thin k J v :=
  fun i hi j hj => h i (s hi) j (s hj)

theorem Thin.frequently_ne (h : Thin k I v) {x : ℝ} (m : I ∈ 𝓝[>] x) :
    ∃ᶠ y in 𝓝[>] x, (k y).2 ≠ v := by
  by_contra! bad
  obtain ⟨z,l,a⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inter_mem m bad)
  obtain ⟨y,p,q⟩ := exists_between (show x < z from l)
  have b := a (show y ∈ Ioc x z from ⟨p,q.le⟩)
  have c := a (show z ∈ Ioc x z from ⟨l,le_rfl⟩)
  obtain ⟨t,w,d⟩ := h _ b.1 _ c.1 q b.2 c.2
  exact d (a ⟨p.trans w.1,w.2.le⟩).2

theorem Thin.preserve {g : ℝ → Strip} (h : Thin k I v) (o : OrdConnected I)
    (change : ∀ x ∈ I, I ∈ 𝓝[>] x → (g x).2 = v → (k x).2 ≠ v →
      ∃ᶠ y in 𝓝[>] x, (g y).2 ≠ v) : Thin g I v := by
  intro i mi j mj lt _ _
  have sub : Ioo i j ⊆ I := Ioo_subset_Icc_self.trans (o.out mi mj)
  have n := Ioo_mem_nhdsGT lt
  obtain ⟨x,ne,xm⟩ := ((h.frequently_ne (mem_of_superset n sub)).and_eventually
    (eventually_mem_set.mpr n)).exists
  by_contra! bad
  have a : Ioo i j ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds xm)
  exact change x (sub xm) (mem_of_superset a sub) (bad _ xm) ne
    (mem_of_superset a fun y b => not_not.mpr (bad y b))

theorem Thin.of_subset {g : ℝ → Strip} (h : Thin k I v) (o : OrdConnected I)
    (s : ∀ x ∈ I, (g x).2 = v → (k x).2 = v) : Thin g I v :=
  h.preserve o fun x m _ y n => (n (s x m y)).elim

private theorem dense_gaps {F : Set ℝ} {f : ℝ → ℝ}
    (c : IsCompact F) (d : ContinuousOn f F) (inj : InjOn f F)
    (split : ∀ i ∈ F, ∀ j ∈ F, i < j → ∃ w ∈ Ioo i j, w ∉ F) :
    Dense (f '' F)ᶜ := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp c
  have emb : Topology.IsEmbedding (F.domRestrict f) :=
    ((continuousOn_iff_continuous_domRestrict.mp d).isClosedEmbedding
      (fun i j h => Subtype.ext (inj i.property j.property h))).isEmbedding
  have thin : IsTotallyDisconnected (f '' F) := by
    rw [← range_domRestrict,emb.isTotallyDisconnected_range,totallyDisconnectedSpace_subtype_iff,
      isTotallyDisconnected_iff_lt]
    exact fun x hx y hy lt => (split x hx y hy lt).imp fun _ w => w.symm
  apply dense_iff_exists_between.mpr
  intro a b ab
  by_contra! h
  obtain ⟨x,ax,xb⟩ := exists_between ab
  obtain ⟨y,xy,yb⟩ := exists_between xb
  have sub (z) (az : a < z) (zb : z < b) : z ∈ f '' F := by
    by_contra hz
    exact zb.not_ge (h z hz az)
  obtain ⟨z,n,lo,hi⟩ := isTotallyDisconnected_iff_lt.mp thin x (sub x ax xb)
    y (sub y (ax.trans xy) yb) xy
  exact n (sub z (ax.trans lo) (hi.trans yb))

theorem Thin.free (h : Thin k I v) (ci : IsCompact I)
    (c : ContinuousOn k I) (inj : InjOn k I) (z : ℝ) {δ : ℝ} (p : 0 < δ) :
    ∃ r ∈ Ioo 0 δ, ∀ i ∈ I, (k i).2 = v → |(k i).1 - z| ≠ r := by
  let F := {i ∈ I | (k i).2 = v}
  have cf : IsCompact F := ci.of_isClosed_subset
    (c.snd.preimage_isClosed_of_isClosed ci.isClosed (isClosed_singleton (x := v)))
    (fun _ hi => hi.1)
  have sub : F ⊆ I := fun _ hi => hi.1
  have cut : ∀ i ∈ F, ∀ j ∈ F, i < j → ∃ w ∈ Ioo i j, w ∉ F := by
    intro i hi j hj lt
    obtain ⟨w,b,miss⟩ := h i hi.1 j hj.1 lt hi.2 hj.2
    exact ⟨w,b,fun e => miss e.2⟩
  let f := fun i => (k i).1 - z
  have d : ContinuousOn f F := (c.fst.sub continuousOn_const).mono sub
  have a : InjOn f F := by
    intro i hi j hj e
    exact inj hi.1 hj.1 (Prod.ext (sub_left_inj.mp e) (hi.2.trans hj.2.symm))
  have b : InjOn (-f) F := fun _ hi _ hj e => a hi hj (neg_injective e)
  have op := (cf.image_of_continuousOn d).isClosed.isOpen_compl
  have dd := (dense_gaps cf d a cut).inter_of_isOpen_left (dense_gaps cf d.neg b cut) op
  obtain ⟨r,hr,n,m⟩ := dense_iff_inter_open.mp dd _ isOpen_Ioo (nonempty_Ioo.mpr p)
  refine ⟨r,hr,?_⟩
  intro i hi e bad
  rcases le_total 0 (f i) with lo|lo
  · exact n ⟨i,⟨hi,e⟩,(abs_of_nonneg lo).symm.trans bad⟩
  exact m ⟨i,⟨hi,e⟩,(abs_of_nonpos lo).symm.trans bad⟩

theorem Thin.gaps (h : Thin k I v) (ci : IsCompact I) (c : ContinuousOn k I) (inj : InjOn k I) :
    Dense {z | ∀ i ∈ I, (k i).2 = v → (k i).1 ≠ z} := by
  apply dense_iff_exists_between.mpr
  intro a b l
  obtain ⟨r,m,w⟩ := h.free ci c inj a (sub_pos.mpr l)
  refine ⟨a+r,?_,lt_add_of_pos_right _ m.1,by linarith [m.2]⟩
  exact fun i mi e eq => w i mi e (by rw [eq,add_sub_cancel_left,abs_of_pos m.1])

end
end Tame.Stack

end
