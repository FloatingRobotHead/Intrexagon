module

public import Intrexagon.CompareSheet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

variable {k f : ℝ → Strip} {L l t r R : ℝ}

theorem OpenHalves.lock_left (s : OpenHalves f L t R) (lt : l < t) :
    fixed_ok f (Icc L l) (Icc l t) {x | 0 ≤ x.1} := by
  intro i mi j mj _ a b
  have lo := s.below i ⟨mi.1,mi.2.trans_lt lt⟩
  have il := mi.2.antisymm (a.resolve_right (not_le.mpr lo)).1
  rcases b with m|m
  · exact le_of_eq (congrArg (fun w => (f w).1) (il.trans (mj.1.antisymm m.2)))
  exact lo.le.trans m

theorem OpenHalves.lock_right (s : OpenHalves f L t R) (tr : t < r) :
    fixed_ok f (Icc t r) (Icc r R) {x | x.1 ≤ 0} := by
  intro i mi j mj _ a b
  have hi := s.above j ⟨tr.trans_le mj.1,mj.2⟩
  have jr := mj.1.antisymm (b.resolve_right (not_le.mpr hi)).2
  rcases a with m|m
  · exact le_of_eq (congrArg (fun w => (f w).1) ((mi.2.antisymm m.1).trans jr))
  exact le_trans m hi.le

theorem OpenHalves.left_by (s : OpenHalves f L t R) (h : Track k L t R)
    (a : LowerBy k f (Icc L t))
    (o : ∀ l ∈ Ioo L t, favorable k (Icc L l) (Icc l t) ∨ unfavorable k (Icc L l) (Icc l t)) :
    LeftCut f L t := by
  intro δ p
  obtain ⟨l,ml,lt⟩ := exists_between (max_lt h.lt (sub_lt_self _ p))
  have ll := (max_lt_iff.mp ml).1
  obtain ⟨M,ap,sm,fx,w⟩ := a.order p isCompact_Icc isCompact_Icc
    (isClosed_le continuous_const continuous_fst) (Icc_subset_Icc_right lt.le) (Icc_subset_Icc_left ll.le)
    (h.cont.mono h.left) (h.inj.mono h.left) (o l ⟨ll,lt⟩) (s.lock_left lt)
  exact ⟨l,⟨ml,lt⟩,M,ap,sm,fun _ m => fx m,Or.inl w⟩

theorem OpenHalves.right_by (s : OpenHalves f L t R) (h : Track k L t R)
    (a : LowerBy k f (Icc t R))
    (o : ∀ r ∈ Ioo t R, favorable k (Icc t r) (Icc r R) ∨ unfavorable k (Icc t r) (Icc r R)) :
    RightCut f t R := by
  intro δ p
  obtain ⟨r,tr,rm⟩ := exists_between (lt_min h.tr (lt_add_of_pos_right _ p))
  have rr := (lt_min_iff.mp rm).1
  obtain ⟨M,ap,sm,fx,w⟩ := a.order p isCompact_Icc isCompact_Icc
    (isClosed_le continuous_fst continuous_const) (Icc_subset_Icc_right rr.le) (Icc_subset_Icc_left tr.le)
    (h.cont.mono h.right) (h.inj.mono h.right) (o r ⟨tr,rr⟩) (s.lock_right tr)
  exact ⟨r,⟨tr,rm⟩,M,ap,sm,fun _ m => fx m,Or.inl w⟩

end
end Tame.Flow

end
