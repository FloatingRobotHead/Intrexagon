module

public import Tame.StandardTorusHeights
public import Tame.StandardTorusProfiles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.OneHole.Extraction.SideDiagram
open Set
noncomputable section
set_option maxHeartbeats 1500000

def Over (p : ScreenPlane) (z : ℝ) : Prop :=
  ∃ w ∈ range (polygonMap standardVertices), (centered w,w 2) = (p,z)

theorem Over.turn {p : ScreenPlane} {z : ℝ} (h : Over p z) : Over p.swap (-z) := by
  let F (x : Space) : Space := !₂[x 1,x 0,-x 2]
  have symm (i : Fin 6) : F (standardVertices i) = standardVertices (3-i) := by
    revert i
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    norm_num [F, standardVertices]
  obtain ⟨w,hw,e⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨F w,?_,rfl⟩
  rw [polygon_trace] at hw ⊢
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨2-i,1-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,?_⟩
  have shift : (2:Fin 6)-i+1 = 3-i := (add_sub_right_comm 2 1 i).symm
  rw [shift,show (2:Fin 6)-i = 3-(i+1) by rw [add_comm i,← sub_sub]; rfl,← symm,← symm]
  ext j
  revert j
  simp [F,edge,Fin.forall_fin_succ,add_comm]

private theorem lift_of_edge {x y z : ℝ} (i : Fin 6) (s d : ℝ)
    (hd : 0 < d) (hs : s ∈ Icc 0 d) (e : closedCentered i (s/d) = ((x,y),z)) :
    Over (x,y) z := by
  refine ⟨edge (standardVertices i) (standardVertices (i+1)) (s/d), ?_, e⟩
  rw [polygon_trace]
  exact mem_iUnion.mpr ⟨i,s/d,⟨div_nonneg hs.1 hd.le,(div_le_one hd).mpr hs.2⟩,rfl⟩

theorem Over.upper {x y z : ℝ} (s : x ≤ y)
    (h : (triangleGauge (x,y) = 1 ∧ z = triangleUpperHeight (x,y)) ∨
         (pentagonGauge (x,y) = 1 ∧ z = pentagonUpperHeight (x,y))) : Over (x,y) z := by

  have side {u : ℝ} (i : -5 ≤ u) (j : u ≤ 7) : Over (-1,u) 1 := by
    refine lift_of_edge 3 (u+5) 12 (by norm_num)
      ⟨by simpa [add_comm] using neg_le_iff_add_nonneg.mp i,(add_le_add_left j 5).trans (by norm_num)⟩ ?_
    norm_num [closedCentered,centered,edge,standardVertices,Fin.reduceFinMk]
    constructor <;> ring
  have diff := abs_of_nonneg (sub_nonneg.mpr s)
  rcases h with ⟨g,rfl⟩|⟨g,rfl⟩
  case' inl =>
    simp only [triangleUpperHeight,min_eq_left s]
    simp only [triangleGauge,diff,show (y-x-(x+y))/2 = -x by ring,max_eq_iff] at g
    rcases g with ⟨face,lo⟩|⟨face,lo⟩ <;> rw [face] at lo
    · obtain rfl : x = -1 := neg_eq_iff_eq_neg.mp face
      norm_num
      rw [div_le_one (by norm_num)] at lo
      exact side (le_trans (by norm_num) s) (by linarith)
    obtain rfl : y = 6-x := eq_sub_of_add_eq' ((div_eq_one_iff_eq (by norm_num)).mp face)
    refine lift_of_edge 4 (x+1) 8 (by norm_num) ⟨by linarith only [lo],by linarith only [s]⟩ ?_
  case' inr =>
    simp only [pentagonUpperHeight,max_eq_right s,diff]
    simp only [pentagonGauge,diff,show (-(y-x)-(x+y))/2 = -y by ring] at g
    obtain ⟨top,lo,hi⟩ := (by simpa only [max_le_iff,div_le_one (by norm_num : (0:ℝ)<4)] using g.le :
      y-x ≤ 4 ∧ x+y ≤ 4 ∧ -y ≤ 1)
    rw [max_eq_iff,max_eq_iff] at g
    rcases g with ⟨face,_⟩|⟨⟨face,_⟩|⟨face,_⟩,_⟩
    case' inl =>
      obtain rfl : y = 4+x := sub_eq_iff_eq_add.mp ((div_eq_one_iff_eq (by norm_num)).mp face)
      have sign : x ≤ 0 := by linarith only [lo]
      rw [min_eq_left (le_sub_iff_add_le.mpr (add_le_of_nonpos_right sign))]
      refine lift_of_edge 0 (x+5) 5 (by norm_num) ⟨by linarith only [hi],add_le_of_nonpos_left sign⟩ ?_
    case' inr.inr.inl =>
      obtain rfl : y = 4-x := eq_sub_of_add_eq' ((div_eq_one_iff_eq (by norm_num)).mp face)
      have sign : 0 ≤ x := by linarith only [top]
      rw [min_eq_right (sub_le_self _ sign)]
      refine lift_of_edge 1 x 4 (by norm_num) ⟨sign,by linarith only [s]⟩ ?_
    case' inr.inr.inr =>
      obtain rfl : y = -1 := neg_eq_iff_eq_neg.mp face
      rw [min_eq_left ((by norm_num : (-1:ℝ) ≤ 0).trans (sub_nonneg.mpr s))]
      exact (side (show -5 ≤ x by linarith) (s.trans (by norm_num))).turn
  all_goals
    norm_num [closedCentered,centered,edge,standardVertices,Fin.reduceFinMk]
    repeat' apply And.intro
    all_goals ring

end
end Tame.OneHole.Extraction.SideDiagram

end
