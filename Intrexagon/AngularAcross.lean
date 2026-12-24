module

public import Intrexagon.AngularTandem

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j x y z u v w r s L R : ℝ} {D E : Set ℝ} {B : Pt}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}

def FullLeft (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Force J K p t i
def FullRight (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[>] t, Force J K p t i

theorem Higher.back (h : Higher J K t p) : Higher J K.back (backwards t) (-p) := by
  filter_upwards [(back_tendsto t).eventually h] with i m a
  simp only [SameAngle,depth,reverse_sight,reverse_view,neg_neg] at a ⊢
  have e : K.curve (backwards i) = K.curve (-i) := by rw [← View.reverse_curve]; rfl
  simp only [SameAngle,depth,proj,alt,ray,e] at m
  exact m a

theorem FullRight.back (h : FullRight J K t p) : FullLeft J K.back (backwards t) (-p) :=
  (back_nhds t).1.frequently (h.mono fun _ v => ⟨v.1.back,ordinary_back v.2⟩)

theorem FullLeft.back (h : FullLeft J K t p) : FullRight J K.back (backwards t) (-p) :=
  (back_nhds t).2.frequently (h.mono fun _ v => ⟨v.1.back,ordinary_back v.2⟩)

theorem Scene.opposed (s : Scene J K t D C p) (up : Higher J K t p)
    (hi : FullLeft J K t p) (f : Across t (StraddleF J K p .plane)) : View.BoxAt K t := by
  obtain ⟨L,R,h,_⟩ := s.higher_arc up univ_mem
  apply h.inward
  intro u ut w tw
  obtain ⟨i,⟨mi,it⟩,j,⟨tj,jm⟩,g⟩ := f _ (max_lt h.lt ut) _ (lt_min h.tr tw)
  obtain ⟨l,⟨il,lt⟩,high⟩ := frequently_iff.mp hi (Ioo_mem_nhdsLT it)
  have lm := mi.trans il
  have ij : (i,j) ∈ Fset J K p .plane L l t R :=
    ⟨⟨(max_lt_iff.mp mi).1.le,il.le⟩,⟨tj,(lt_min_iff.mp jm).1.le⟩,g⟩
  obtain ⟨a,r,first⟩ := h.first lt ⟨_,ij⟩
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := first.mem
  have rm := (first.first _ _ ij).trans_lt jm
  have ll := (max_lt_iff.mp lm).1
  have rr' := (lt_min_iff.mp rm).1
  by_cases non : ∀ x ∈ Ico l t, ∀ y ∈ Icc r R, ¬ StraddleB J K p .plane x y
  · have v : Short J K p .plane L a l t t r R :=
      ⟨⟨la,al,lt,le_rfl,tr,h.tr.le,rr,high.B (h.off _ ⟨ll.le,lt.le.trans h.tr.le⟩),q⟩,
        tr,first.before,non⟩
    refine ⟨l,⟨lm,lt⟩,r,⟨tr,rm⟩,?_⟩
    rcases eq_or_ne (proj J K p l) (proj J K p r) with e|n
    · exact (s.short_same h v ll rr' e).inward lt tr
    exact h.short_distinct v s.dust ll rr' n
  push Not at non
  obtain ⟨x,⟨lx,xt⟩,y,⟨ry,yr⟩,b⟩ := non
  have v : Covered J K p .plane L x t r R :=
    ⟨a,y,⟨la,al.trans lx,xt,tr.le.trans ry,tr,yr,rr,b,q⟩,ry⟩
  exact ⟨x,⟨lm.trans_le lx,xt⟩,r,⟨tr,rm⟩,
    (v.off_level h.toOrdArc s.dust (ll.trans_le lx) rr').inward xt tr⟩

theorem Scene.both_full (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (up : Higher J K t p)
    (x : FullLeft J K t p) (y : FullRight J K t p) : View.BoxAt K t := by
  by_cases hf : Across t (StraddleF J K p .plane)
  · exact s.opposed up x hf
  by_cases hb : Across t (StraddleB J K p .plane)
  · exact View.box_back_iff.mp (b.opposed up.back y.back hb.back_B)
  obtain ⟨a,at',d,td,m⟩ := missing_of_not_across hf
  obtain ⟨a',at'',d',td',m'⟩ := missing_of_not_across hb
  obtain ⟨L,R,h,q⟩ := s.higher_arc up (inter_mem (Ioo_mem_nhds at' td) (Ioo_mem_nhds at'' td'))
  have lo := q (left_mem_Icc.mpr (h.lt.trans h.tr).le)
  have hi := q (right_mem_Icc.mpr (h.lt.trans h.tr).le)
  apply h.inward
  intro u ut w tw
  obtain ⟨l,ml,v⟩ := frequently_iff.mp x (Ioo_mem_nhdsLT (max_lt h.lt ut))
  obtain ⟨r,mr,z⟩ := frequently_iff.mp y (Ioo_mem_nhdsGT (lt_min h.tr tw))
  refine ⟨l,ml,r,mr,(s.pinned h ⟨(max_lt_iff.mp ml.1).1,ml.2⟩
    ⟨mr.1,(lt_min_iff.mp mr.2).1⟩ v z ?_ ?_).inward ml.2 mr.1⟩
  · exact fun _ i _ j => m' _ ⟨lo.2.1.trans_le i.1,i.2⟩ _ ⟨j.1,j.2.trans_lt hi.2.2⟩
  exact fun _ i _ j => m _ ⟨lo.1.1.trans_le i.1,i.2⟩ _ ⟨j.1,j.2.trans_lt hi.1.2⟩

end
end Tame.Angle

end
