module

public import Intrexagon.MarkedLine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace V] {H P : (ℝ × V) ≃ₜ (ℝ × V)} {A D : Set (ℝ × V)} {r : ℝ}

theorem Rising.marked (h : Rising H) : Marked H := by
  intro A a ne D op i K cp O o check Q q
  obtain ⟨G,g,t⟩ := h.sequence
  have qn : ∀ᶠ n in atTop, G n ∈ Q := t.eventually (eventually_mem_set.mpr q)
  obtain ⟨δ,p,u⟩ := a.isCompact.exists_thickening_subset_open op i
  let T (n) := H.trans (G n).symm
  have cv : Tendsto T atTop (𝓝 (Homeomorph.refl _)) := by
    rw [← H.self_trans_symm]
    exact hcomp (hconst H) (hsymm t)
  have b (n) : Rising (T n) := by
    have y := (g n).1.symm
    exact ⟨fun x => (y.base _).trans (h.base x),fun x z e l => y.lt _ _
      ((h.base x).trans (e.trans (h.base z).symm)) (h.lt _ _ e l)⟩
  choose E m d z v using fun n => (b n).clamp ne p
  have ck : IsCompact (cthickening δ A) := a.isCompact.cthickening
  have et : Tendsto (fun n => (pair (E n)).1) atTop (𝓝 (ContinuousMap.id _)) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro S k
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pe
    filter_upwards [hclose cv k pe] with n y x hx
    rw [dist_comm]
    exact (d n x).trans_lt (y x hx)
  have exact_near : ∀ᶠ n in atTop, EqOn ((E n).trans (G n)) H (thickening (δ/2) A) := by
    filter_upwards [hclose cv ck (show 0 < δ/4 by positivity)] with n y x hx
    have j := thickening_subset_cthickening _ _ (thickening_mono (half_le_self p.le) _ hx)
    change G n (E n x) = H x
    rw [v n x hx (y x j)]
    exact (G n).apply_symm_apply _
  have sn (x) (hx : x ∈ A) : thickening (δ/2) A ∈ 𝓝 x :=
    isOpen_thickening.mem_nhds (self_subset_thickening (half_pos p) _ hx)
  have graph := check.replace (F := fun n => (E n).trans (G n)) cp o ((pair_conv.mp t).fst_nhds.compCM et) a
    (fun x hx => ⟨_,sn x hx,exact_near⟩)
  obtain ⟨n,gn,cn,en⟩ := (qn.and graph).exists
  exact ⟨G n,E n,(g n).2,m n,gn,(z n).mono (compl_subset_compl.mpr u),cn,en⟩

omit [ProperSpace V] in
theorem Made.both_marked (p : Made f) :
    ∀ [ProperSpace U] [ProperSpace V], Marked f ∧ Marked f.symm := by
  induction p with
  | flat p => intros; exact ⟨p.marked,p.symm.marked⟩
  | line p => intros; exact ⟨p.marked,p.symm.marked⟩
  | symm _ ih => intros; exact ⟨ih.2,ih.1⟩
  | trans _ _ ih ig => intros; exact ⟨ih.1.trans ig.1,ig.2.trans ih.2⟩
  | limit m t s ih =>
    intros
    refine ⟨Marked.limit s t m (fun n => (ih n).1),?_⟩
    exact Marked.limit s.symm (pair_conv.mp (hsymm (pair_conv.mpr t)))
      (fun n => (m n).symm) (fun n => (ih n).2)

theorem Made.marked [ProperSpace U] (p : Made f) : Marked f := p.both_marked.1

end
end Tame.PL

end
