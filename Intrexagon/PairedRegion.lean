module

public import Intrexagon.WingTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P Q W : Set ℝ} {u v : Z} {H : Set Z}

variable {w a₀ a₁ : ℝ} {Y : Set ℝ}

theorem PairFrame.first_window (h : PairFrame g L l r R) (m : b ∈ ({l,r} : Set ℝ))
    {P : ℝ → Prop} (e : ∀ᶠ i in 𝓝[insert b (Ioo l r)] b, P i) :
    ∃ x y : ℝ, x < y ∧ Icc x y ⊆ insert b (Ioo l r) ∧ Icc x y ∈ 𝓝[insert b (Ioo l r)] b ∧
      (x = b ∨ y = b) ∧ (∀ i ∈ Icc x y, P i) := by
  have bm : b ∈ Icc l r := m.elim (fun a => a.symm ▸ left_mem_Icc.mpr h.gap.le)
    (fun a => (mem_singleton_iff.mp a).symm ▸ right_mem_Icc.mpr h.gap.le)
  have n : insert b (Ioo l r) ∈ 𝓝[Icc l r] b := near_between self_mem_nhdsWithin
  have ne : ∀ᶠ i in 𝓝[Icc l r] b, i ∈ insert b (Ioo l r) ∧ P i := by
    filter_upwards [n,mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp e)]
      with i v w using ⟨v,w v⟩
  obtain ⟨x,y,xy,_,v,edge,z⟩ := endpoint_window h.gap
    (m.imp Eq.symm fun e => (mem_singleton_iff.mp e).symm) ne
  exact ⟨x,y,xy,fun _ c => (z _ c).1,nhdsWithin_mono _ (insert_subset bm Ioo_subset_Icc_self) v,
    edge,fun _ c => (z _ c).2⟩

structure PairedTip (g : ℝ → Strip) (L l r R b : ℝ) : Prop where
  frame : PairFrame g L l r R
  mark : b ∈ ({l,r} : Set ℝ)
  joint : SingleJoint g L l r R b
  off : (g b).2.2 ≠ 0
  weak : WeakErrors g (Icc L R) (Ioo l r) (wings L l r R)
  buffer : ∃ z < (g b).1, ∀ s ∈ Ioo l r, (g s).2 = (g b).2 → (g s).1 < z
  region : TipProtected g b (Ioo l r) (wings L l r R)

theorem GuardPlan.region (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f)
    (gap : OutsideGap f L R b Y W a₀ a₁)
    (equ : EqOn g f (insert b (wings L l r R)))
    (tr : Traced J K p g (Icc L R) (Ioo l r) (wings L l r R))
    (tracks : Tracks g b (Ioo l r) (proj J K p)) :
    TipProtected g b (Ioo l r) (wings L l r R) := by
  apply TipProtected.of_shields h.dust h.survey.lines equ tr tracks
  intro z zb
  have n := h.joint.mem
  have za : z < alt J K p b := zb.trans_eq (congrArg Prod.fst h.same)
  have q0 : ∀ᶠ i in 𝓝[insert b (Ioo l r)] b, z < alt J K p i ∧ i ∉ Y :=
    mem_nhdsWithin_of_mem_nhds (inter_mem
      ((alt_ct (h.target.live b n)).eventually (lt_mem_nhds za))
      (q.cy.isClosed.isOpen_compl.mem_nhds q.my))
  obtain ⟨A,C,ac,d,k,_,inside⟩ := h.frame.first_window h.mark q0
  have sub : Icc A C ⊆ Icc L R := d.trans (insert_subset n h.frame.pieces.first)
  have ss : Icc A C ⊆ Icc x y := by
    intro i mi
    rcases d mi with e|e
    · rcases q.edge with a|a
      · rw [e,← a]; exact left_mem_Icc.mpr q.window.le
      rw [e,← a]; exact right_mem_Icc.mpr q.window.le
    exact Ioo_subset_Icc_self (q.starts i e (inside _ mi).2)
  have safe := q.protect h gap (zb.trans gap.hi).le ac ss
    (Eventually.of_forall fun _ _ _ a _ _ m => a.trans_lt (inside _ m).1)
  exact ⟨A,C,k,h.target.small (sub (left_mem_Icc.mpr ac.le)).1 (sub (right_mem_Icc.mpr ac.le)).2,
    fun _ x => h.target.live _ (sub x),safe⟩

end
end Tame.Level

end
