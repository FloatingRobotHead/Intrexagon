module

public import Intrexagon.SoloExhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I Q V : Set ℝ} {u v : Z}
open Engulf

theorem solo_of_gap {S : Set ℝ} {T : Set Z} (c : ContinuousOn f I) (inj : InjOn f I)
    (inner : Ioo l r ⊆ I) (ext : S ⊆ I) (ks : IsCompact S) (wing : Q ⊆ S)
    (k : Graph.Thin T) (m : i ∈ Ioo l r) (outside : i ∉ S) (y : (f i).2 = u)
    (o : ∃ j ∈ S, (f j).2 = u ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ S ∧ (f j).2 = u ∧ (f j).1 < (f i).1) →
      ∃ U, Side U u ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝[I] j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, IsClosed V ∧ ∃ z U, Clear.Solo f I (Ioo l r) Q V z u U T := by
  have out : f i ∉ f '' S := by
    rintro ⟨j,mj,e⟩
    exact outside (inj (ext mj) (inner m) e ▸ mj)
  obtain ⟨ρ,q,a⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ks.image_of_continuousOn (c.mono ext)).isClosed.isOpen_compl.mem_nhds out)
  let z := (f i).1 + ρ
  have zi : (f i).1 < z := lt_add_of_pos_right _ q
  let E := visits f S u ∩ (fun x => (f x).1) ⁻¹' Iic z
  have kv := visits_compact ks (c.mono ext) u
  have ke : IsCompact E := kv.of_isClosed_subset
    ((c.fst.mono (t := visits f S u) (fun _ v => ext v.1)).preimage_isClosed_of_isClosed
      kv.isClosed isClosed_Iic) inter_subset_left
  have gap (j) (h : j ∈ E) : j ∈ S ∧ (f j).2 = u ∧ (f j).1 < (f i).1 := by
    refine ⟨h.1.1,h.1.2,?_⟩
    by_contra! no
    have upper : (f j).1 ≤ (f i).1 + ρ := h.2
    apply a _ (mem_image_of_mem f h.1.1)
    rw [mem_closedBall,Prod.dist_eq,h.1.2,y,dist_self,max_le_iff,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr no)]
    exact ⟨by linarith,q.le⟩
  obtain ⟨j,mj,eq,lt⟩ := o
  obtain ⟨U,side,arm,tip⟩ := wall E ke ⟨j,⟨mj,eq⟩,(lt.trans zi).le⟩ gap
  have openI := isOpen_Ioo.mem_nhds m
  have ci := (c.fst i (inner m)).continuousAt (mem_of_superset openI inner)
  have e := (eventually_mem_set.mpr openI).and ((ci.eventually (gt_mem_nhds zi)).and tip)
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr e))
  refine ⟨V,v,cl,z,U,side,k,?_,?_⟩
  · intro x mx
    by_cases s : x ∈ S
    · by_cases b : (f x).1 ≤ z
      · exact (arm x ⟨⟨s,mx.2⟩,b⟩).mono fun _ h _ _ => h
      filter_upwards [(c.fst x mx.1).eventually (lt_mem_nhds (not_le.mp b))]
        with _ h a using (h.not_gt a).elim
    filter_upwards [(eventually_mem_set.mpr (ks.isClosed.isOpen_compl.mem_nhds s :
      Sᶜ ∈ 𝓝 x)).filter_mono nhdsWithin_le_nhds] with _ h _ b using (h (wing b)).elim
  intro x _ hx
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (sub hx)

theorem MiddleData.solo_gap {T : Set Z} (h : MiddleData J K p L l t r R f)
    (q : (f r).2 = (f l).2) (k : Graph.Thin T)
    (m : i ∈ Ioo l r) (y : (f i).2 = (f l).2)
    (o : ∃ j ∈ Icc L l ∪ Icc r R, (f j).2 = (f l).2 ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ Icc L l ∪ Icc r R ∧ (f j).2 = (f l).2 ∧ (f j).1 < (f i).1) →
      ∃ U, Side U (f l).2 ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) l {l,r} ∅ V := by
  have off : i ∉ Icc L l ∪ Icc r R :=
    fun v => v.elim (fun c => m.1.not_ge c.2) (fun c => m.2.not_ge c.1)
  obtain ⟨V,hV,cl,z,U,a⟩ := solo_of_gap (Q := wings L l r R) h.frame.cont h.frame.inj
    h.frame.pieces.first h.frame.exterior (isCompact_Icc.union isCompact_Icc)
    (union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self) k m off y o (by
      intro E ke ne sub
      obtain ⟨U,side,arm,tip⟩ := wall E ke ne sub
      exact ⟨U,side,fun j v => (arm j v).filter_mono nhdsWithin_le_nhds,tip⟩)
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  refine ⟨V,hV,solo_available a cl (middle_disjoint _ _ _ _) h.frame.whole h.frame.cont
    h.frame.inj sm (Or.inl rfl) ?_ id continuous_id (fun _ _ => rfl) (fun _ _ => rfl) (by simp)⟩
  rintro _ (rfl|rfl)
  · exact ⟨h.frame.cuts.1,fun h => lt_irrefl _ h.1,rfl⟩
  exact ⟨h.frame.cuts.2,fun h => lt_irrefl _ h.2,q⟩

end
end Tame.Level

end
