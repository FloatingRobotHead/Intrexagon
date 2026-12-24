module

public import Intrexagon.FirstMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord Stack
noncomputable section

structure Comparisons (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  cover : ∀ {L l r R}, ClearArc J K p L t R → L < l → r < R →
    Covered J K p m L l t r R → Inward J K p L l t r R
  short : ∀ {L l r R a d}, Secluded J K p L t R → L < l → r < R →
    Short J K p m L a l t d r R → (proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l)) →
    Inward J K p L l t r R
  upper : ∀ {L l r R a}, Stable J K p L t R → L < l → l < t → r < R →
    UpperShort J K p m L a l t r R → Inward J K p L l t r R
  twins : ∀ {L l r R}, Stable J K p L t R → Missing (StraddleF J K p m) L t R →
    Missing (StraddleB J K p m) L t R → L < l → l < t → t < r → r < R →
    UpperCut J K p L l t → UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t) →
    Inward J K p L l t r R

variable {J : Camera} {K : Knot} {p L l t r R : ℝ} {m : Mode}

theorem Comparisons.shape (h : Comparisons J K p t m)
    (rev : Comparisons J K.back (-p) (backwards t) m) (s : Secluded J K p L t R)
    (ll : L < l) (rr : r < R) (sh : Shape J K p m L l t r R (Quiet J K p t)) :
    Inward J K p L l t r R := by
  rcases sh with c|⟨a,d,g,u⟩|⟨a,d,g,u⟩
  · exact h.cover s.toClearArc ll rr c
  · exact h.short s ll rr g u
  apply Inward.reverse
  exact rev.short s.back (sub_lt_sub_left rr _) (sub_lt_sub_left ll _) g
    (Or.inl (by simpa only [proj,alt,back_ray] using u.symm))

theorem Comparisons.opposed (h : Comparisons J K p t m) (sp : Split J K p)
    (s : Stable J K p L t R) (hi : UpperFrom J K p t (𝓝[<] t))
    (f : Across t (StraddleF J K p m)) : View.BoxAt K t := by
  apply s.box_inward s.v sp
  intro u ut w tw
  obtain ⟨x,xm,y,ym,g⟩ := s.opposed hi f ut tw
  have lx := (max_lt_iff.mp xm.1).1
  have yr := (lt_min_iff.mp ym.2).1
  refine ⟨x,xm,y,ym,?_⟩
  rcases g with c|⟨a,z⟩
  · exact h.cover s.toClearArc lx yr c
  exact h.upper s lx xm.2 yr z

theorem Comparisons.box (h : Comparisons J K p t m)
    (rev : Comparisons J K.back (-p) (backwards t) m) (v : Chosen J K p t) (sp : Split J K p)
    (ordered : ∀ {L R}, OrderedSides J K p m L t R → View.BoxAt K t)
    (back : ∀ {L R}, OrderedSides J K.back (-p) m L (backwards t) R →
      View.BoxAt K.back (backwards t))
    (fail : ¬ View.BoxAt K t) (f : Forms J K p t m) : View.BoxAt K t := by
  cases f with
  | ordered no left right =>
    obtain ⟨L,R,s⟩ := v.orderedSides left right no
    exact ordered s
  | reversed no right left =>
    have a : ¬ UpperFrom J K.back (-p) (backwards t) (𝓝[<] (backwards t)) := by
      intro x
      have b := (back_nhds (backwards t)).2.frequently
        (p := Higher J K.back.back (- -p) (planeSites J K.back (-p) (backwards t)).1
          (planeSites J K.back (-p) (backwards t)).2) (x.mono fun _ u => u.back)
      rw [site_eq (back_on v.mark)] at b
      exact right (by simpa only [UpperFrom,back_twice,neg_neg,back_back] using b)
    have b : ¬ LowerFrom J K.back (-p) (backwards t) (𝓝[>] (backwards t)) :=
      fun x => left (by simpa only [back_twice,neg_neg,back_back] using x.back v.back)
    have c : ¬ Across (backwards t) (StraddleB J K.back (-p) m) :=
      fun x => no (by simpa only [back_twice,neg_neg,back_back] using x.back_B)
    obtain ⟨L,R,s⟩ := v.back.orderedSides a b c
    exact View.box_back_iff.mp (back s)
  | high l r all =>
    obtain ⟨_,_,s⟩ := v.stable fail l r
    obtain ⟨f,b,x,y⟩ := all
    obtain ⟨_,_,s',F,B⟩ := s.without f b
    apply s'.box_inward v sp
    intro u ut w tw
    obtain ⟨i,mi,j,mj,c,d⟩ := s'.twins x y ut tw
    exact ⟨i,mi,j,mj,h.twins s' F B (max_lt_iff.mp mi.1).1 mi.2 mj.1 (lt_min_iff.mp mj.2).1 c d⟩
  | forward l r f hi =>
    obtain ⟨_,_,s⟩ := v.stable fail l r
    exact h.opposed sp s hi f
  | backward l r b hi =>
    obtain ⟨_,_,s⟩ := v.stable fail l r
    exact View.box_back_iff.mp (rev.opposed (split_back sp) s.back (hi.back v) b.back_B)
  | remaining l r both left right =>
    obtain ⟨L,R,s⟩ := v.secluded fail l r left right
    apply s.box_inward v sp
    intro u ut w tw
    obtain ⟨i,mi,j,mj,g⟩ := s.choose both.2 both.1 ut tw
    exact ⟨i,mi,j,mj,h.shape rev s (max_lt_iff.mp mi.1).1 (lt_min_iff.mp mj.2).1 g⟩

end
end Tame.Level

end
