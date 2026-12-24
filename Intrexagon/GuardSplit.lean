module

public import Intrexagon.HighGroups

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t k i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {D Q P : Set ℝ} {s : Bool}

theorem Target.bond_closed (r : Target J K p L t R) (v : Chosen J K p t)
    (lj : L ≤ j) (ji : j < i) (ir : i ≤ R)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Bond J K p w.2 w.1) :
    Bond J K p j i := by
  have hi := r.live i ⟨lj.trans ji.le,ir⟩
  have hj := r.live j ⟨lj,ji.le.trans ir⟩
  obtain ⟨u,cu,f⟩ := exists_seq_forall_of_frequently h
  obtain ⟨_,zi,fi⟩ := hi.near tendsto_const_nhds cu.fst_nhds
  obtain ⟨_,zj,fj⟩ := hj.near tendsto_const_nhds cu.snd_nhds
  have same := tendsto_nhds_unique (fj.congr (fun n => (f n).same)) fi
  have le := le_of_tendsto_of_tendsto zj zi (Eventually.of_forall fun n => (f n).lt.le)
  exact ⟨hj,hi,same,le.lt_of_ne (r.diff_alt v.faithful lj ji ir same)⟩

def PrefixSign (J : Camera) (K : Knot) (p k w : ℝ) (s : Bool) (P Q : Set ℝ) :=
  ∀ i ∈ P, i ≤ w → ordinate J K p i = k → ∀ j ∈ Q, Bond J K p j i →
    ¬ Access J K p k s j i

theorem TerminalB.split_after (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (full : CompletePair J K p m d b)
    (fin : FinalSign J K p (ordinate J K p b) s b d)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (inc : ∀ i ∈ P, Icc d i ⊆ D) :
    ∃ w ∈ Icc d R, (w = R ∨ ordinate J K p w ≠ ordinate J K p b) ∧
      PrefixSign J K p (ordinate J K p b) w s P Q := by
  let k := ordinate J K p b
  let W := {u : ℝ × ℝ | u.1 ∈ P ∧ u.2 ∈ Q ∧ ordinate J K p u.1 = k ∧
    Bond J K p u.2 u.1 ∧ Access J K p k s u.2 u.1}
  by_cases hit : W.Nonempty
  · have sub : W ⊆ Icc d R ×ˢ closure Q := by
      rintro ⟨i,j⟩ ⟨mi,mj,y,f,z⟩
      obtain ⟨u,bi,ir⟩ := c _ mi
      refine ⟨⟨?_,ir⟩,subset_closure mj⟩
      have j0 := a _ (subset_closure mj)
      exact le_of_not_gt fun h => B.through_full r v dr sg full fin j j0.1 i u
        j0.2.1 (op j mj) bi ir (Or.inl h.le) y f z
    have all := closure_minimal sub (isClosed_Icc.prod isClosed_closure)
    have cq : IsCompact (closure Q) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (fun _ mj => (a _ mj).2)
    have cp := (isCompact_Icc.prod cq).of_isClosed_subset isClosed_closure all
    obtain ⟨⟨h,x⟩,hitmin,minimal⟩ := cp.exists_isMinOn (hit.mono subset_closure)
      continuous_fst.continuousOn
    obtain ⟨⟨dh,hr⟩,mx⟩ := all hitmin
    obtain ⟨ux,lx,xb⟩ := a _ mx
    obtain ⟨u,mu⟩ := hit
    have md : h ∈ D := inc _ mu.1 ⟨dh,minimal (subset_closure mu)⟩
    have near := mem_closure_iff_frequently.mp hitmin
    have bond := r.bond_closed v.reg.v lx (xb.trans_lt (B.lt.trans_le dh)) hr
      (near.mono fun _ z => z.2.2.2.1)
    have acc : Access J K p k s x h := far_closed (near.mono fun _ z => z.2.2.2.2)
    have gap : ∃ w ∈ Icc d h, ordinate J K p w ≠ k := by
      by_contra! z
      have ed : Earlier J K p m h d := by
        right
        rw [z h ⟨dh,le_rfl⟩]
        exact ⟨sg.1,z⟩
      exact B.on_last r lb dr ux md xb dh hr ed sg.1 fin bond acc
    obtain ⟨w,⟨dw,wh⟩,off⟩ := gap
    refine ⟨w,⟨dw,wh.trans hr⟩,Or.inr off,?_⟩
    intro i mi iw y j mj f z
    have hi : h ≤ i := minimal (subset_closure (show (i,j) ∈ W from ⟨mi,mj,y,f,z⟩))
    exact off ((iw.antisymm (wh.trans hi)) ▸ y)
  exact ⟨R,⟨dr,le_rfl⟩,Or.inl rfl,fun i mi _ y j mj f z =>
    hit ⟨(i,j),mi,mj,y,f,z⟩⟩

end
end Tame.Level

end
