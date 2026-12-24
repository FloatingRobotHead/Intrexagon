module

public import Intrexagon.Listed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def ends (S : Set ℝ) : Set ℝ :=
  {x | x ∈ S ∧ ((∃ u < x, ∀ y ∈ Ioo u x, y ∉ S) ∨ (∃ v > x, ∀ y ∈ Ioo x v, y ∉ S))}

theorem ends_countable (S : Set ℝ) : (ends S).Countable := by
  let L (u : ℚ) := {x ∈ S | u < x ∧ ∀ y ∈ Ioo (u:ℝ) x, y ∉ S}
  let R (v : ℚ) := {x ∈ S | x < v ∧ ∀ y ∈ Ioo x (v:ℝ), y ∉ S}
  have l (u) : (L u).Subsingleton := by
    rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
    exact le_antisymm (le_of_not_gt fun h => c _ ⟨e,h⟩ d)
      (le_of_not_gt fun h => f _ ⟨b,h⟩ a)
  have r (v) : (R v).Subsingleton := by
    rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
    exact le_antisymm (le_of_not_gt fun h => f _ ⟨h,b⟩ a)
      (le_of_not_gt fun h => c _ ⟨h,e⟩ d)
  have ct : ((⋃ u, L u) ∪ ⋃ v, R v).Countable :=
    (countable_iUnion fun u => (l u).countable).union (countable_iUnion fun v => (r v).countable)
  apply ct.mono
  rintro x ⟨a,⟨u,b,c⟩|⟨v,b,c⟩⟩
  · obtain ⟨q,uq,qx⟩ := exists_rat_btwn b
    exact Or.inl (mem_iUnion.mpr ⟨q,a,qx,fun y h => c y ⟨uq.trans h.1,h.2⟩⟩)
  · obtain ⟨q,xq,qv⟩ := exists_rat_btwn b
    exact Or.inr (mem_iUnion.mpr ⟨q,a,xq,fun y h => c y ⟨h.1,h.2.trans qv⟩⟩)

def bothSet (g : ℝ → ℝ) := {u | g u = 0 ∧ Plus g u ∧ Minus g u}
def pins (g : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  insert t (ends {u | g u = 0} ∪ ends (bothSet g) ∪ listed g)

def catalog (g : ℝ → ℝ) (t : ℝ) : Set (Set ℝ) :=
  family g ∪ (fun i => {i}) '' pins g t

theorem catalog_countable (g : ℝ → ℝ) (t : ℝ) : (catalog g t).Countable :=
  (family_countable g).union (((((ends_countable _).union (ends_countable _)).union
    (listed_countable g)).insert t).image _)

variable {g : ℝ → ℝ} {i a b t : ℝ}

theorem center (g : ℝ → ℝ) (t : ℝ) : t ∈ pins g t := mem_insert _ _

theorem pin_left (gi : g i = 0) (l : a < i) (off : ∀ u ∈ Ioo a i, g u ≠ 0) :
    i ∈ pins g t :=
  Or.inr (Or.inl (Or.inl ⟨gi,Or.inl ⟨a,l,off⟩⟩))

theorem pin_right (gi : g i = 0) (r : i < b) (off : ∀ u ∈ Ioo i b, g u ≠ 0) :
    i ∈ pins g t :=
  Or.inr (Or.inl (Or.inl ⟨gi,Or.inr ⟨b,r,off⟩⟩))

theorem unpinned {S : Set ℝ} (m : i ∈ S) (h : i ∉ ends S) :
    (∀ a < i, ∃ x ∈ Ioo a i, x ∈ S) ∧ (∀ b > i, ∃ x ∈ Ioo i b, x ∈ S) := by
  constructor
  · intro a ai
    by_contra! no
    exact h ⟨m,Or.inl ⟨a,ai,no⟩⟩
  · intro b ib
    by_contra! no
    exact h ⟨m,Or.inr ⟨b,ib,no⟩⟩

theorem edge_right (cg : Continuous g) (ab : a < b) (pa : 0 < g a) (gb : g b = 0) :
    ∃ i ∈ Ioc a b, g i = 0 ∧ i ∈ pins g t ∧ Plus g i := by
  obtain ⟨i,⟨⟨ai,ib⟩,gi⟩,first⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq cg (continuous_const (y := (0:ℝ))))).exists_isLeast
      (show (Icc a b ∩ {x | g x = 0}).Nonempty from ⟨b,⟨ab.le,le_rfl⟩,gb⟩)
  have l : a < i := ai.lt_of_ne (by rintro rfl; exact pa.ne' gi)
  have pos (u) (hu : u ∈ Ioo a i) : 0 < g u := by
    by_contra! n
    obtain ⟨v,⟨av,vu⟩,gv⟩ := intermediate_value_Icc' hu.1.le cg.continuousOn
      (show (0:ℝ) ∈ Icc (g u) (g a) from ⟨n,pa.le⟩)
    exact (vu.trans_lt hu.2).not_ge (first ⟨⟨av,vu.trans (hu.2.le.trans ib)⟩,gv⟩)
  refine ⟨i,⟨l,ib⟩,gi,pin_left gi l (fun u hu => (pos u hu).ne'),?_⟩
  apply frequently_iff.mpr
  intro S m
  obtain ⟨x,y,⟨xi,iy⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,h,k⟩ := exists_between (max_lt xi l)
  exact ⟨u,sub ⟨(le_max_left _ _).trans_lt h,k.trans iy⟩,pos u ⟨(le_max_right _ _).trans_lt h,k⟩⟩

theorem edge_left (cg : Continuous g) (ab : a < b) (ga : g a = 0) (pb : 0 < g b) :
    ∃ i ∈ Ico a b, g i = 0 ∧ i ∈ pins g t ∧ Plus g i := by
  obtain ⟨i,⟨⟨ai,ib⟩,gi⟩,last⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq cg (continuous_const (y := (0:ℝ))))).exists_isGreatest
      (show (Icc a b ∩ {x | g x = 0}).Nonempty from ⟨a,⟨le_rfl,ab.le⟩,ga⟩)
  have r : i < b := ib.lt_of_ne (by rintro rfl; exact pb.ne' gi)
  have pos (u) (hu : u ∈ Ioo i b) : 0 < g u := by
    by_contra! n
    obtain ⟨v,⟨uv,vb⟩,gv⟩ := intermediate_value_Icc hu.2.le cg.continuousOn
      (show (0:ℝ) ∈ Icc (g u) (g b) from ⟨n,pb.le⟩)
    exact (hu.1.trans_le uv).not_ge (last ⟨⟨(ai.trans hu.1.le).trans uv,vb⟩,gv⟩)
  refine ⟨i,⟨ai,r⟩,gi,pin_right gi r (fun u hu => (pos u hu).ne'),?_⟩
  apply frequently_iff.mpr
  intro S m
  obtain ⟨x,y,⟨xi,iy⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,h,k⟩ := exists_between (lt_min iy r)
  exact ⟨u,sub ⟨xi.trans h,k.trans_le (min_le_left _ _)⟩,pos u ⟨h,k.trans_le (min_le_right _ _)⟩⟩

end
end Tame.Level

end
