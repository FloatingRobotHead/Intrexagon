module

public import Intrexagon.OrdinaryMax

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j l r x y u w s L R : ℝ}

theorem OrdArc.Bcompact (s : OrdArc J K p L t R) (q : QuietAxis J K p L t R) (tr : t < r) :
    IsCompact (Bset J K p .plane L t r R) := by
  have sub : Bset J K p .plane L t r R ⊆ Icc L t ×ˢ Icc r R :=
    fun _ u => ⟨⟨u.1.1,u.1.2.le⟩,u.2.1⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  rintro ⟨i,j⟩ m
  obtain ⟨⟨li,it⟩,⟨rj,jr⟩⟩ := closure_minimal sub (isClosed_Icc.prod isClosed_Icc) m
  have ij := it.trans_lt (tr.trans_le rj)
  have b := s.limitB li ij jr ((near_of_closure m).mono fun _ e => e.2.2)
  refine ⟨⟨li,it.lt_of_ne ?_⟩,⟨rj,jr⟩,b⟩
  intro e
  exact q i ⟨li,ij.le.trans jr⟩ j ⟨li.trans ij.le,jr⟩ ij (.inl b) (congrArg _ e)

theorem OrdArc.Fcompact (s : OrdArc J K p L t R) (q : QuietAxis J K p L t R) (lt : l < t) :
    IsCompact (Fset J K p .plane L l t R) := by
  exact compact_forward (s.back.Bcompact q.back (sub_lt_sub_left lt _))

end
end Tame.Level

end
