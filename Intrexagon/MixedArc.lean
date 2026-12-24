module

public import Intrexagon.MixedTypes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y u v w r s L R : ℝ} {D E V : Set ℝ}
  {A B : Pt} {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M : Strip ≃ₜ Strip} {f : ℝ → Strip}

structure MixedArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop extends OrdArc J K p L t R where
  low : ∀ i ∈ Ico L t, proj J K p i = proj J K p t → Force J K p i t
  high : ∀ i ∈ Ioc t R, proj J K p i = proj J K p t → Force J K p t i
  missing : Missing (StraddleB J K p .plane) L t R

theorem Scene.mixed_arc (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) (v : V ∈ 𝓝 t) :
    ∃ L R, MixedArc J K p L t R ∧ Icc L R ⊆ V := by
  have left : ¬ FullLeft J K t p := s.one_left l
  have right : ¬ LowRight J K t p := fun g => b.one_left g.back r.back
  have rv := eventually_nhdsWithin_iff.mp (not_frequently.mp right)
  obtain ⟨A,B,h,_⟩ := s.around univ_mem
  obtain ⟨x,⟨ax,xt⟩,g⟩ := frequently_iff.mp l (Ioo_mem_nhdsLT h.lt)
  obtain ⟨L,R,y,d⟩ := s.around (inter_mem v (inter_mem (Ioo_mem_nhds xt h.tr)
    (inter_mem (left_neighborhood left) rv)))
  have mt := y.live _ ⟨y.lt.le,y.tr.le⟩
  refine ⟨L,R,⟨y,?_,?_,?_⟩,fun _ q => (d q).1⟩
  · intro i u e
    have mi := y.track.left (Ico_subset_Icc_self u)
    rcases (y.diff_alt y.core.faithful u.1 u.2 y.tr.le e).lt_or_gt with k|k
    · exact s.mixed_down m ⟨y.live _ mi,mt,e,k⟩
    exact ((d mi).2.2.1 u.2.le (s.mixed_up m ⟨mt,y.live _ mi,e.symm,k⟩)).elim
  · intro i u e
    have mi := y.track.right (Ioc_subset_Icc_self u)
    rcases (y.diff_alt y.core.faithful y.lt.le u.1 u.2 e.symm).lt_or_gt with k|k
    · exact s.mixed_up m ⟨mt,y.live _ mi,e.symm,k⟩
    exact ((d mi).2.2.2 u.1 (s.mixed_down m ⟨y.live _ mi,mt,e,k⟩)).elim
  intro i mi j mj e
  have u := y.track.left (Ico_subset_Icc_self mi)
  have w := y.track.right (Ioc_subset_Icc_self mj)
  exact h.core.guard h.toTarget ax.le (d u).2.1.1 mi.2 mj.1 (d w).2.1.2.le
    g.1 e.bond s.off g.2 (e.ordinary (y.off _ u))

theorem MixedArc.order (h : MixedArc J K p L t R) : CentralOrder J K p L t R := by
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ a b
  have l : alt J K p i ≤ alt J K p t := mi.2.eq_or_lt.elim
    (fun e => (congrArg _ e).le) (fun g => (h.low _ ⟨mi.1,g⟩ a).1.lt.le)
  have r : alt J K p t ≤ alt J K p j := mj.1.eq_or_lt.elim
    (fun e => (congrArg _ e).le) (fun g => (h.high _ ⟨g,mj.2⟩ b).1.lt.le)
  exact l.trans r

def LeftRule (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ f, OpenHalves f L t R → LowerBy (Chord.image J K p) f (Icc L t) → LeftCut f L t

theorem MixedArc.box (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (r : FullRight J K t p) (rule : LeftRule J K p L t R) : View.BoxAt K t := by
  obtain ⟨M,ap,op,left,right⟩ := h.track.split h.order (h.misses s.dust.sparse h.missing h.order)
  have a : Above J K p t t R := fun i m n e => (h.high _ ⟨m.1.lt_of_ne n.symm,m.2⟩ e).1.lt
  have cut := s.right_rule h.toOrdArc a r _ op right
  exact h.toOrdArc.box_of_cuts (h.core.split.thin h.short h.live) ap left right op
    (rule _ op left) cut

end
end Tame.Angle

end
