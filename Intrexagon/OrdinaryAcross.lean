module

public import Intrexagon.OrdinaryMiddle
public import Intrexagon.FinishEnds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j l r x y z u w s L R : ℝ}
open Stack

theorem OrdArc.inward (h : OrdArc J K p L t R)
    (a : ∀ u < t, ∀ w > t, ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Inward J K p L l t r R) : View.BoxAt K t := by
  apply h.core.split.box h.core.faithful h.lt h.tr h.short h.live
  intro δ pos
  obtain ⟨_,⟨ll,_⟩,_,⟨_,rr⟩,x,⟨lx,xt⟩,y,⟨ty,yr⟩,mov⟩ :=
    a (t-δ) (sub_lt_self _ pos) (t+δ) (lt_add_of_pos_right _ pos)
  obtain ⟨M,ap,b,c⟩ := mov δ pos
  exact ⟨x,⟨(max_lt_iff.mp ll).2.trans_le lx,xt⟩,y,⟨ty,yr.trans_lt (lt_min_iff.mp rr).2⟩,
    M,ap,b,Or.inl c⟩

theorem OrdArc.both (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (rev : Graph.CleanPlane J K.back (-p)) (q : QuietAxis J K p L t R)
    (b : Across t (StraddleB J K p .plane)) (f : Across t (StraddleF J K p .plane)) :
    View.BoxAt K t := by
  apply h.inward
  intro u ut w tw
  obtain ⟨l,ml,r,mr,s⟩ := h.choose q b f ut tw
  have ll := (max_lt_iff.mp ml.1).1
  have rr := (lt_min_iff.mp mr.2).1
  refine ⟨l,ml,r,mr,?_⟩
  rcases s with g|⟨a,d,s,e⟩|⟨a,d,s,e⟩
  · exact (Covered.off_level g h dust ll rr).inward ml.2 mr.1
  · exact s.off_level h dust ll rr (e.resolve_right id) q finish_ends
  apply Inward.reverse
  apply s.off_level h.back rev (sub_lt_sub_left rr _) (sub_lt_sub_left ll _) _ q.back finish_ends
  simpa only [proj,alt,back_ray] using (show proj J K p r ≠ proj J K p l from e.symm)

theorem OrdArc.trim (h : OrdArc J K p L t R) (xt : x < t) (ty : t < y) :
    ∃ l ∈ Ioo (max L x) t, ∃ r ∈ Ioo t (min R y), OrdArc J K p l t r := by
  obtain ⟨i,m,it⟩ := exists_rat_btwn (max_lt h.lt xt)
  obtain ⟨j,tj,n⟩ := exists_rat_btwn (lt_min h.tr ty)
  have li := (max_lt_iff.mp m).1.le
  have jr := (lt_min_iff.mp n).1.le
  have s := Icc_subset_Icc li jr
  exact ⟨_,⟨m,it⟩,_,⟨tj,n⟩,⟨it,tj,jr.trans_lt h.rp,h.pl.trans_le (add_le_add_left li _),
    fun _ a => h.live _ (s a)⟩,h.core,fun _ a => h.off _ (s a),i,j,rfl,rfl⟩

theorem OrdArc.one (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (iso : IsolatedAxis J K p L t R) (miss : ¬ Across t (StraddleB J K p .plane)) :
    View.BoxAt K t := by
  obtain ⟨a,at',b,tb,n⟩ := missing_of_not_across miss
  obtain ⟨l,ml,r,mr,s⟩ := h.trim at' tb
  obtain ⟨ll,al⟩ := max_lt_iff.mp ml.1
  obtain ⟨rr,rb⟩ := lt_min_iff.mp mr.2
  exact s.separate dust (fun _ m => iso _ (Icc_subset_Icc ll.le rr.le m))
    fun _ mi _ mj => n _ ⟨al.trans_le mi.1,mi.2⟩ _ ⟨mj.1,mj.2.trans_lt rb⟩

theorem IsolatedAxis.back (h : IsolatedAxis J K p L t R) :
    IsolatedAxis J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  intro i m e
  rw [proj_backwards,reverse_proj] at e
  have z := h _ (reverse_icc m) e
  rw [← back_back i,z]

theorem OrdArc.isolated (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (rev : Graph.CleanPlane J K.back (-p)) (iso : IsolatedAxis J K p L t R) :
    View.BoxAt K t := by
  by_cases b : Across t (StraddleB J K p .plane)
  case neg => exact h.one dust iso b
  by_cases f : Across t (StraddleF J K p .plane)
  · exact h.both dust rev iso.quiet b f
  apply View.box_back_iff.mp
  apply h.back.one rev iso.back
  intro z
  apply f
  simpa only [back_twice,neg_neg,back_back] using z.back_B

end
end Tame.Level

end
