module

public import Intrexagon.HighestMate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Covered (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) :=
  ∃ a d, Guards J K p m L a l t d r R ∧ r ≤ d

structure UpperShort (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t r R : ℝ) : Prop where
  high : UpperCut J K p L l t
  first : FirstF J K p m L l t R a r
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j

variable {J : Camera} {K : Knot} {p L l a t R r : ℝ} {m : Mode}

theorem Stable.opposed (s : Stable J K p L t R)
    (hi : UpperFrom J K p t (𝓝[<] t)) (f : Across t (StraddleF J K p m))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Covered J K p m L l t r R ∨ ∃ a, UpperShort J K p m L a l t r R := by
  obtain ⟨i,⟨mi,it⟩,j,⟨tj,jm⟩,g⟩ := f _ (max_lt s.lt ut) _ (lt_min s.tr tw)
  obtain ⟨l,⟨ml,lt⟩,high⟩ := s.highest hi it
  have il := (max_lt_iff.mp ml).2
  have lm := mi.trans il
  have ij : (i,j) ∈ Fset J K p m L l t R :=
    ⟨⟨(max_lt_iff.mp mi).1.le,il.le⟩,⟨tj,(lt_min_iff.mp jm).1.le⟩,g⟩
  obtain ⟨a,r,first⟩ := FirstF.of_compact (s.Fcompact s.v s.fail s.left lt) ⟨_,ij⟩
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := first.mem
  have rm := (first.first _ _ ij).trans_lt jm
  by_cases non : ∀ x ∈ Ico l t, ∀ y ∈ Icc r R, ¬ StraddleB J K p m x y
  · exact ⟨l,⟨lm,lt⟩,r,⟨tr,rm⟩,Or.inr ⟨a,high,first,non⟩⟩
  push Not at non
  obtain ⟨x,⟨lx,xt⟩,y,⟨ry,yr⟩,b⟩ := non
  exact ⟨x,⟨lm.trans_le lx,xt⟩,r,⟨tr,rm⟩,Or.inl
    ⟨a,y,⟨la,al.trans lx,xt,tr.le.trans ry,tr,yr,rr,b,q⟩,ry⟩⟩

theorem Stable.twins (s : Stable J K p L t R)
    (hi : UpperFrom J K p t (𝓝[<] t)) (hj : UpperFrom J K p t (𝓝[>] t))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), UpperCut J K p L l t ∧
      UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t) := by
  obtain ⟨l,ml,cl⟩ := s.highest hi ut
  obtain ⟨i,⟨mi,it⟩,ci⟩ := s.back.highest (hj.back s.v)
    (show backwards w < backwards t from sub_lt_sub_left tw _)
  obtain ⟨ri,wi⟩ := max_lt_iff.mp mi
  exact ⟨l,ml,backwards i,⟨lt_sub_comm.mp it,lt_min (sub_lt_comm.mp ri)
    (sub_lt_comm.mp wi)⟩,cl,by rwa [back_back]⟩

end
end Tame.Level

end
