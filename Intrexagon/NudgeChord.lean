module

public import Intrexagon.FreeDirection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot}

theorem over_left (g : Over J K p i j c d) (l : front J K p i) :
    ∀ᶠ u in 𝓝 i, Over J K p u j c d := by
  have u := view_ct l
  have v := alt_ct l
  have cr : ContinuousAt (fun k => r (proj J K p k) (proj J K p j) (proj J K p c)
      (proj J K p d) (alt J K p k) (alt J K p j) (alt J K p c) (alt J K p d)) i := by
    unfold r q Chord.t f s det
    fun_prop
  have ct : ContinuousAt (fun k => Chord.t (proj J K p k) (proj J K p j) (proj J K p c)) i :=
    by unfold Chord.t det; fun_prop
  have cf : ContinuousAt (fun k => f (proj J K p k) (proj J K p c) (proj J K p d)) i :=
    by unfold f det; fun_prop
  have cq : ContinuousAt (fun k => q (proj J K p k) (proj J K p j) (proj J K p c)
      (proj J K p d)) i := (cf.add continuousAt_const).sub ct
  filter_upwards [(cf.mul cr).eventually (lt_mem_nhds (Cross.above g)),
    (cf.mul continuousAt_const).eventually (lt_mem_nhds (Cross.first g)),
    (cf.mul ct).eventually (lt_mem_nhds (Cross.second g)),
    (cf.mul cq).eventually (lt_mem_nhds (Cross.third g))]
    with k w x y z
  exact ⟨w,x,y,z⟩

theorem nudge_one (h : i ∈ Icc L R) (m : j ∈ Icc L R) (lt : i < j)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (g : Over J K p i j c d) :
    ∃ u ∈ Ioo L R, ∃ v ∈ Ioo L R, u < v ∧ Over J K p u v c d := by
  have l := h.1.trans_lt (lt.trans_le m.2)
  have r {i} (hi : i ∈ Icc L R) : ∃ᶠ u in 𝓝 i, u ∈ Ioo L R :=
    mem_closure_iff_frequently.mp (by rwa [closure_Ioo l.ne])
  obtain ⟨u,w,a,x⟩ := ((r h).and_eventually
    ((over_left g (live _ h)).and (gt_mem_nhds lt))).exists
  obtain ⟨v,z,b,y⟩ := ((r m).and_eventually
    ((over_left a.swap (live _ m)).and (lt_mem_nhds x))).exists
  exact ⟨u,w,v,z,y,b.swap⟩

theorem Bond.from_chord (F : Bond J K p a c) (all : OrdinaryFull J K p a c)
    (la : a ≤ L) (rc : R ≤ c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (fd : front J K p d)
    (mi : i ∈ Icc L R) (mj : j ∈ Icc L R) (ne : i ≠ j)
    (g : Over J K p i j c d) : Minor.HasCertificate K := by
  have h : ∃ u ∈ Ioo L R, ∃ v ∈ Ioo L R, u < v ∧ Over J K p u v c d :=
    ne.lt_or_gt.elim (fun x => nudge_one mi mj x live g)
      (fun x => nudge_one mj mi x live g.swap)
  obtain ⟨u,w,v,z,lt,e⟩ := h
  exact one_chord (la.trans_lt w.1) lt (z.2.trans_le rc) cd dp pa F.low
    (live _ (Ioo_subset_Icc_self w)) (live _ (Ioo_subset_Icc_self z)) F.high fd F.lt e
    (can_aim (Or.inl (all.room _)))

end
end Tame.Level

end
