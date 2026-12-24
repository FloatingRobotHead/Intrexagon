module

public import Intrexagon.WeakFiber
public import Intrexagon.VisitHulls

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q B W : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

variable {Y : Set ℝ} {w : ℝ}

structure JointData (J : Camera) (K : Knot) (p L l t r R b : ℝ) (f : ℝ → Strip) : Prop
    extends MiddleData J K p L l t r R f where
  mark : b ∈ ({l,r} : Set ℝ)
  joint : SingleJoint f L l r R b
  original : AtFiber J K p f (Icc L R) (f b).2
  nz : (f b).2.2 ≠ 0

theorem PreparedPair.jointData (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (m : b ∈ ({l,r} : Set ℝ))
    (n : ordinate J K p b ≠ 0) : JointData J K p L l t r R b f := by
  have y : (f l).2 ≠ (f r).2 := by
    rw [h.cuts _ (.inl rfl),h.cuts _ (.inr rfl)]
    exact d
  refine ⟨h.toMiddleData,m,h.frame.single y m,?_,?_⟩
  · rw [h.cuts _ m]
    exact (h.read b m n).fiber
  rw [h.cuts _ m]
  exact n

theorem JointData.ejected_at (h : JointData J K p L l t r R b f)
    (e : PairEjection f L l r R F (f b).2 B M) (a : M (f b) = f b) :
    JointData J K p L l t r R b (M ∘ f) := by
  refine ⟨h.ejected e,h.mark,h.joint.ejected h.frame e a,?_,?_⟩
  · rw [show (M ∘ f) b = f b from a]
    exact h.original.ejected e
  rw [show (M ∘ f) b = f b from a]
  exact h.nz

theorem JointData.same (h : JointData J K p L l t r R b f) :
    f b = Chord.image J K p b := h.original.here ⟨h.joint.mem,rfl⟩

theorem JointData.ne (h : JointData J K p L l t r R b f) (mi : i ∈ Ioo l r) : i ≠ b :=
  fun e => h.mark.elim (fun u => mi.1.ne (e.trans u).symm)
    (fun u => mi.2.ne (e.trans (mem_singleton_iff.mp u)))

structure RemoteSets (J : Camera) (K : Knot) (p L R b : ℝ) (Y W : Set ℝ) : Prop where
  cy : IsCompact Y
  cw : IsCompact W
  sy : Y ⊆ Icc L R
  sw : W ⊆ Icc L R
  my : b ∉ Y
  mw : b ∉ W
  ty : ∀ i ∈ Y, ¬ Force J K p b i
  tw : ∀ j ∈ W, ¬ Force J K p j b

structure OutsideGap (f : ℝ → Strip) (L R b : ℝ) (Y W : Set ℝ) (z w : ℝ) : Prop where
  lo : z < (f b).1
  hi : (f b).1 < w
  free_lo : GapAt f (Icc L R) (f b).2 z
  free_hi : GapAt f (Icc L R) (f b).2 w
  first : ∀ i ∈ Y, (f i).2 = (f b).2 → (f i).1 < z
  last : ∀ j ∈ W, (f j).2 = (f b).2 → w < (f j).1

def distant (f : ℝ → Strip) (b : ℝ) (Y W : Set ℝ) :=
  (Y ∩ (fun i => (f i).1) ⁻¹' Ici (f b).1) ∪ (W ∩ (fun j => (f j).1) ⁻¹' Iic (f b).1)

theorem RemoteSets.compact (q : RemoteSets J K p L R b Y W) (c : ContinuousOn f (Icc L R)) :
    IsCompact (distant f b Y W) :=
  (q.cy.of_isClosed_subset ((c.fst.mono q.sy).preimage_isClosed_of_isClosed
    q.cy.isClosed isClosed_Ici) inter_subset_left).union
  (q.cw.of_isClosed_subset ((c.fst.mono q.sw).preimage_isClosed_of_isClosed
    q.cw.isClosed isClosed_Iic) inter_subset_left)

theorem JointData.remote_removable (h : JointData J K p L l t r R b f)
    (q : RemoteSets J K p L R b Y W) :
    RemovableAt f (Icc L R) b (distant f b Y W) := by
  apply h.removable h.joint h.original h.nz
  intro i mi v
  have a : (f i).1 = alt J K p i := congrArg Prod.fst (h.original.here v)
  have c : (f b).1 = alt J K p b := congrArg Prod.fst h.same
  rcases mi with u|u
  · exact ⟨fun e => q.my (e ▸ u.1),q.ty _ u.1,
      fun g => (show (f b).1 ≤ (f i).1 from u.2).not_gt (a.trans_lt (g.1.lt.trans_eq c.symm))⟩
  exact ⟨fun e => q.mw (e ▸ u.1),
    fun g => (show (f i).1 ≤ (f b).1 from u.2).not_gt (c.trans_lt (g.1.lt.trans_eq a.symm)),q.tw _ u.1⟩

theorem RemoteSets.gap (q : RemoteSets J K p L R b Y W) (h : PairFrame f L l r R)
    (g : ∀ i ∈ visits f (Icc L R) (f b).2, i ∉ distant f b Y W) :
    ∃ z w, OutsideGap f L R b Y W z w := by
  have y := h.cont.mono q.sy
  have x := h.cont.mono q.sw
  have a (i) (m : i ∈ visits f Y (f b).2) : (f i).1 < (f b).1 :=
    lt_of_not_ge fun v => g i ⟨q.sy m.1,m.2⟩ (.inl ⟨m.1,v⟩)
  have c (j) (m : j ∈ visits f W (f b).2) : -(f j).1 < -(f b).1 :=
    neg_lt_neg (lt_of_not_ge fun v => g j ⟨q.sw m.1,m.2⟩ (.inr ⟨m.1,v⟩))
  obtain ⟨u,l0,v⟩ := compact_below (visits_compact q.cy y (f b).2)
    (y.fst.mono (fun _ m => m.1)) a
  obtain ⟨s,l1,d⟩ := compact_below (visits_compact q.cw x (f b).2)
    (x.fst.neg.mono (fun _ m => m.1)) c
  have gaps := (h.thin (f b).2).gaps isCompact_Icc h.cont h.inj
  obtain ⟨z,l,uz,zb⟩ := gaps.exists_between l0
  obtain ⟨w,r,bw,ws⟩ := gaps.exists_between (show (f b).1 < -s by linarith)
  refine ⟨z,w,zb,bw,l,r,fun i m e => (v i ⟨m,e⟩).trans uz,?_⟩
  intro i m e
  have a : -(f i).1 < s := d i ⟨m,e⟩
  linarith only [a,ws]

theorem JointData.cap (h : JointData J K p L l t r R b f) (q : RemoteSets J K p L R b Y W)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M z w, Stack.Small M δ ∧ PairEjection f L l r R F (f b).2 (distant f b Y W) M ∧
      M (f b) = f b ∧ JointData J K p L l t r R b (M ∘ f) ∧ OutsideGap (M ∘ f) L R b Y W z w := by
  obtain ⟨M,s,e,v⟩ := h.eject_compact h.joint cf fr (q.compact h.frame.cont)
    (h.remote_removable q) pos
  have a := v.at_point h.joint.mem
  have g := h.ejected_at e a
  obtain ⟨z,w,j⟩ := q.gap g.frame (by
    intro i m
    have u : (M (f i)).2 = (f b).2 := m.2.trans (congrArg Prod.snd a)
    simpa only [distant,Function.comp_apply,e.height] using (e.removes i m.1 u).1)
  exact ⟨M,z,w,s,e,a,g,j⟩

theorem Repair.prepend (n : Repair (M ∘ f) I P Q b δ N)
    (a : PL.Made M) (k : ∀ x, (M x).1 = x.1) (fix : EqOn M id (wall (f b).2 δ))
    (e : M (f b) = f b) : Repair f I P Q b δ (M.trans N) := by
  have g := n.fixed
  rw [show (M ∘ f) b = f b from e] at g
  exact ⟨a.trans n.approx,fun x => (n.height _).trans (k _),fixed_trans fix g,
    n.thin,n.frame,n.clear⟩

end
end Tame.Level

end
