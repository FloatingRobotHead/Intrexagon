module

public import Intrexagon.AngularSpans

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y z u w r s L R : ℝ}
open Graph Level
variable {l : ℝ}

theorem UpperArc.no_lower (s : UpperArc J K p L t R)
    (m : i ∈ Icc L R) (ne : i ≠ t) (b : Bond J K p i t) : False :=
  (s.above _ m ne b.same).not_gt b.lt

theorem UpperArc.Fcompact (s : UpperArc J K p L t R) (lt : l < t) :
    IsCompact (Fset J K p .plane L l t R) := by
  have sub : Fset J K p .plane L l t R ⊆ Icc L l ×ˢ Icc t R :=
    fun _ u => ⟨u.1,u.2.1.1.le,u.2.1.2⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  rintro ⟨i,j⟩ m
  obtain ⟨⟨li,il⟩,⟨tj,jr⟩⟩ := closure_minimal sub (isClosed_Icc.prod isClosed_Icc) m
  have ij := il.trans_lt (lt.trans_le tj)
  have f := s.limitF li ij jr ((near_of_closure m).mono fun _ e => e.2.2)
  refine ⟨⟨li,il⟩,⟨tj.lt_of_ne ?_,jr⟩,f⟩
  intro e
  change t = j at e
  subst j
  exact s.no_lower ⟨li,ij.le.trans jr⟩ (il.trans_lt lt).ne f.bond

theorem UpperArc.first (s : UpperArc J K p L t R) (lt : l < t)
    (hit : (Fset J K p .plane L l t R).Nonempty) :
    ∃ a r, FirstF J K p .plane L l t R a r := by
  have cp := s.Fcompact lt
  obtain ⟨⟨i,r⟩,ir,low⟩ := cp.exists_isMinOn hit continuous_snd.continuousOn
  have cp' := cp.inter_right (isClosed_eq continuous_snd (continuous_const (y := r)))
  obtain ⟨⟨a,u⟩,⟨au,e⟩,min⟩ := cp'.exists_isMinOn ⟨(i,r),ir,rfl⟩ continuous_fst.continuousOn
  change u = r at e
  subst u
  exact ⟨a,r,au,fun x c h => low (a := (x,c)) h,
    fun x h => min (a := (x,r)) ⟨h,rfl⟩⟩

theorem UpperArc.short_weak (s : UpperArc J K p L t R)
    (g : Short J K p .plane L a l t t r R) : WeakMiddle J K p .plane L l r R := by
  apply g.toGuards.ordinary_weak s.toOrdArc
  intro i mi j mj dj
  rcases dj.eq_or_lt with k|k
  · subst j
    exact fun f => s.no_lower ⟨mi.1,(mi.2.trans g.lt).le.trans s.tr.le⟩
      (mi.2.trans g.lt).ne f.bond
  exact g.noF _ (Ico_subset_Icc_self mi) _ ⟨k,mj.2⟩

theorem UpperArc.short_distinct (h : UpperArc J K p L t R)
    (g : Short J K p .plane L a l t t r R)
    (dust : CleanPlane J K p) (ll : L < l) (rr : r < R)
    (ne : proj J K p l ≠ proj J K p r) :
    Inward J K p L l t r R := by
  have frame := h.frame ll (g.lt.trans g.tr) rr
  have w := h.short_weak g
  have s : ShortOrdinary J K p L a l t r R :=
    ⟨h.toTarget,h.core,frame,g.lt,g.tr,g.start,g.al,g.f,g.noF,g.noB,h.bounds,fun _ => ne,
      fun n => ⟨t,⟨g.td,g.gap⟩,g.b.bond,g.b.ordinary n⟩,
      fun _ z => h.no_lower frame.cuts.1 g.lt.ne z.1⟩
  rcases s.ends (.inl (h.off _ frame.cuts.1)) with z|⟨c,u,z⟩
  · exact (frame.movable (finish_ends z (h.prepare dust frame w))).inward g.lt g.tr
  have a := u.frame frame g.lt
  exact ⟨l,⟨le_rfl,g.lt⟩,c,u.inside,a.movable (finish_ends z (h.prepare dust a (u.weak w)))⟩

end
end Tame.Angle

end
