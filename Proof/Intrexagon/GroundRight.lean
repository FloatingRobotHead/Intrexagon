module

public import Intrexagon.GroundMotion
public import Intrexagon.GlideSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a c d i j k x y z u v w r s L R : ℝ} {D E V : Set ℝ}
  {C U : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

theorem Scene.right_closed (s : Scene J K t D C p)
    (h : OrdArc J K p L t R) (mr : r ∈ Ioo t R) (a : Force J K p t r)
    (op : OpenHalves f L t R) (low : LowerBy (Chord.image J K p) f (Icc t R)) :
    ClosedMotion f t r R belowPlane := by
  have sub : Icc t R ⊆ Icc L R := h.track.right
  have d : SplitAt t r R (Ico t r) (Ioc r R) := Or.inl ⟨rfl,rfl⟩
  have v := h.plain sub Subset.rfl low
  have k := d.pieces mr v.cont v.inj
  have mt := left_mem_Icc.mpr h.tr.le
  have nr := h.off r (sub (Ioo_subset_Icc_self mr))
  have pr := op.above r (Ioo_subset_Ioc_self mr)
  have fr : HalfFrame f t r R t (Ico t r) (Ioc r R) belowPlane := by
    refine ⟨mr,d,k,v.thin,below_closed,below_safe,pr.not_ge,?_,?_,?_⟩
    · exact fun i m v => m.1.eq_of_not_lt (fun g => (op.above i ⟨g,m.2⟩).not_ge v) |>.symm
    · exact fun _ _ y _ => le_trans y pr.le
    exact fun _ m y => ((op.above _ ⟨mr.1.trans m.1,m.2⟩).not_ge y).elim
  have tr : Traced J K p f (Icc t R) (Ico t r) (Ioc r R) := by
    apply v.traced k (fun _ m => h.off _ (sub m))
    intro i mi j mj lt g
    have ti := mi.1.lt_of_ne (fun eq => by
      subst i
      exact (op.above _ ⟨mr.1.trans mj.1,mj.2⟩).not_ge (lt.le.trans op.zero.le))
    exact h.core.guard h.toTarget h.lt.le ti mi.2 mj.1 mj.2
      a.1 g nr a.2
  have w := tr.errors k s.dust.sparse
  have land : Landing f t r R := by
    refine ⟨mr,k.cont,k.inj,fr.thin,?_,op.zero,op.above⟩
    obtain ⟨V,g,q⟩ := w.small
    refine ⟨V,g,?_⟩
    rw [← Clear.adverse_bad k] at q
    rintro _ ⟨j,mj,i,mi,⟨u,v,a⟩,e,y⟩
    exact q ⟨j,mj,i,mi,⟨u,Ioo_subset_Ico_self v,a⟩,e,y⟩
  have eq : (f r).2 = (f t).2 := (low.fixed land.marks.2).trans (a.1.same.symm.trans (low.fixed mt).symm)
  apply land.close fr eq w
  intro i mi y o
  apply land.solo_gap eq s.dust.sparse mi y o
  intro E c n e
  have z : ∀ j ∈ E, Bond J K p t j ∧ Bond J K p j i ∧ ¬ OrdinaryFull J K p j i := by
    intro j mj
    obtain ⟨m,u,l⟩ := e j mj
    have tj := v.ordered _ (land.exterior m) _ mt
      (op.zero.trans_lt (op.above j ⟨mr.1.trans_le m.1,m.2⟩)) u
    have ji := v.ordered _ (land.inner mi) _ (land.exterior m) l (y.trans u.symm)
    refine ⟨tj,ji,?_⟩
    rcases m.1.eq_or_lt with q|q
    · subst j
      have right := h.protect_right h.core h.lt.le le_rfl mr.1 mr.2.le (a.forward nr) nr
      exact (s.unprotected ji tj (s.protect tj ji mi right (Or.inl (Ioc_mem_nhdsGT mr.2)))).elim
    exact h.core.guard h.toTarget h.lt.le mi.1 mi.2 q m.2 a.1 ji nr a.2
  obtain ⟨U,side,arm,edge⟩ := s.compact_barrier c n z
  have et : (f t).2 = proj J K p t := low.fixed mt
  refine ⟨U,et.symm ▸ side,?_,?_⟩
  · intro j mj
    filter_upwards [self_mem_nhdsWithin,(arm j mj).filter_mono nhdsWithin_le_nhds] with x m g
    exact (low.fixed m).symm ▸ g
  filter_upwards [isOpen_Ioo.mem_nhds mi,edge] with x v g
  have f0 : (f x).2 = proj J K p x := low.fixed (land.inner v)
  rwa [f0]

theorem Scene.right_rule (s : Scene J K t D C p) : RightRule J K t p := by
  intro L R h _ o f op low δ pos
  obtain ⟨r,m,a⟩ := frequently_iff.mp o (Ioo_mem_nhdsGT (lt_min h.tr (lt_add_of_pos_right t pos)))
  exact ⟨r,m,(s.right_closed h ⟨m.1,(lt_min_iff.mp m.2).1⟩ a op low).right δ pos⟩

end
end Tame.Angle

end
