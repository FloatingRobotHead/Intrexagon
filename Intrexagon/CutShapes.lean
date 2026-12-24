module

public import Intrexagon.CutMinima

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure Guards (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t d r R : ℝ) : Prop where
  start : L ≤ a
  al : a ≤ l
  lt : l < t
  td : t ≤ d
  tr : t < r
  dr : d ≤ R
  endR : r ≤ R
  b : StraddleB J K p m l d
  f : StraddleF J K p m a r

structure Short (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t d r R : ℝ) : Prop
    extends Guards J K p m L a l t d r R where
  gap : d < r
  noF : ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p m i j
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j

def Shape (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) (Q : Pt → Prop) :=
  (∃ a d, Guards J K p m L a l t d r R ∧ r ≤ d) ∨
  (∃ a d, Short J K p m L a l t d r R ∧ (proj J K p l ≠ proj J K p r ∨ Q (proj J K p l))) ∨
  (∃ a d, Short J K.back (-p) m (backwards R) a (backwards r) (backwards t) d
    (backwards l) (backwards L) ∧ proj J K p l ≠ proj J K p r)

variable {J : Camera} {K : Knot} {p L a l i j t r d R x y : ℝ} {m : Mode}

theorem StraddleB.back (h : StraddleB J K p m i j) :
    StraddleF J K.back (-p) m (backwards j) (backwards i) := by
  simpa only [StraddleF,back_twice,neg_neg,back_back] using h

theorem FirstF.before (f : FirstF J K p m L l t R a r) :
    ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p m i j := by
  rintro i hi j ⟨tj,jr⟩ h
  exact jr.not_ge (f.first _ _ ⟨hi,⟨tj,jr.le.trans f.mem.2.1.2⟩,h⟩)

theorem LastB.after (b : LastB J K p m L t r R x y) (xl : x < l) :
    ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j := by
  rintro i ⟨li,it⟩ j hj h
  exact (xl.trans_le li).not_ge (b.last _ _ ⟨⟨b.mem.1.1.trans (xl.le.trans li),it⟩,hj,h⟩)

theorem LastB.reversed (b : LastB J K p m L t r R x y)
    (f : FirstF J K p m L l t R a r) (lt : l < t) (xa : x < a) :
    Short J K.back (-p) m (backwards R) (backwards y) (backwards r) (backwards t)
      (backwards a) (backwards x) (backwards L) := by
  obtain ⟨⟨lx,xt⟩,⟨ry,yr⟩,h⟩ := b.mem
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := f.mem
  have at' := al.trans_lt lt
  have xl := xa.trans_le al
  refine ⟨⟨sub_le_sub_left yr _,sub_le_sub_left ry _,sub_lt_sub_left tr _,
    sub_le_sub_left at'.le _,sub_lt_sub_left xt _,sub_le_sub_left la _,sub_le_sub_left lx _,
    q,h.back⟩,sub_lt_sub_left xa _,?_,?_⟩
  · rintro i mi j ⟨tj,jx⟩ u
    have same : StraddleB J K p m (backwards j) (backwards i) := by
      simpa only [StraddleF,back_twice,neg_neg] using u
    have xj : x < backwards j := lt_sub_comm.mp jx
    apply xj.not_ge
    exact b.last _ _ ⟨⟨lx.trans xj.le,sub_lt_comm.mp tj⟩,
      reverse_icc mi,same⟩
  rintro i mi j ⟨xj,jl⟩ u
  have same : StraddleF J K p m (backwards j) (backwards i) := by
    simpa only [StraddleF,back_back] using u
  have jx : backwards j ≤ x := sub_le_comm.mp xj
  have ja := jx.trans_lt xa
  have jl' : backwards j ∈ Icc L l := ⟨le_sub_comm.mp jl,jx.trans xl.le⟩
  have ir := reverse_ico mi
  rcases ir.2.eq_or_lt with eq|small
  · rw [eq] at same
    exact ja.not_ge (f.tie _ ⟨jl',⟨tr,rr⟩,same⟩)
  exact f.before _ jl' _ ⟨ir.1,small⟩ same

def Outer (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t d R : ℝ) :=
  ∀ i j, (i,j) ∈ Bset J K p m L t d R → proj J K p i = proj J K p l → l ≤ i

theorem cut_shapes (f : FirstF J K p m L l t R a r) (b : LastB J K p m L t r R x y)
    (lt : l < t) (td : t ≤ d) (dr : d ≤ R) (g : StraddleB J K p m l d)
    {Q : Pt → Prop} (good : Q (proj J K p l) ∨ Outer J K p m L l t d R) :
    Shape J K p m L l t r R Q ∨ Shape J K p m L x t r R Q := by
  obtain ⟨⟨lx,xt⟩,⟨ry,yr⟩,h⟩ := b.mem
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := f.mem
  rcases le_or_gt a x with ax|xa
  · exact Or.inr (Or.inl ⟨a,y,⟨la,ax,xt,tr.le.trans ry,tr,yr,rr,h,q⟩,ry⟩)
  have xl := xa.trans_le al
  have small : d < r := lt_of_not_ge fun rd => b.after xl l ⟨le_rfl,lt⟩ d ⟨rd,dr⟩ g
  have sh : Short J K p m L a l t d r R :=
    ⟨⟨la,al,lt,td,tr,dr,rr,g,q⟩,small,f.before,b.after xl⟩
  by_cases matchable : proj J K p l ≠ proj J K p r ∨ Q (proj J K p l)
  · exact Or.inl (Or.inr (Or.inl ⟨a,d,sh,matchable⟩))
  push Not at matchable
  have out := good.resolve_left matchable.2
  have ne : proj J K p x ≠ proj J K p r := by
    intro e
    exact xl.not_ge (out x y ⟨⟨lx,xt⟩,⟨small.le.trans ry,yr⟩,h⟩
      (e.trans matchable.1.symm))
  exact Or.inr (Or.inr (Or.inr ⟨_,_,b.reversed f lt xa,ne⟩))

end
end Tame.Level

end
