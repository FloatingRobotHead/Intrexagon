module

public import Intrexagon.WingReverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

structure LeftCover (J : Camera) (K : Knot) (p t : ℝ) (m : Mode)
    (k w L l r d R : ℝ) : Prop where
  target : Target J K p L t R
  survey : Survey J K p t m
  signed : Signed m k
  anchor : Chosen (layer J k) K p w
  gap : l < r
  reach : r ≤ d
  finish : d ≤ R
  active : StraddleB J K p m l d

def Clashes (J : Camera) (K : Knot) (p k l r d : ℝ) (s : Bool) :=
  (ordinate J K p l = k ∧ Facing (orients (!s) (level J K p k)) (Ioo l r) l) ∨
    (r = d ∧ ordinate J K p r = k ∧ Facing (orients (!s) (level J K p k)) (Ioo l r) r)

theorem OpenRule.reach (u : OpenRule J K p k (Ioo l d) (Ico L l) s) (rd : r ≤ d)
    (no : ¬ CanMoveWing J K p k (Ioo l r) (Ico L l)) : Clashes J K p k l r d s := by
  have inc : Ioo l r ⊆ Ioo l d := Ioo_subset_Ioo le_rfl rd
  have v := u.shrink inc Subset.rfl
  by_contra n
  apply no
  refine ⟨s,v,?_⟩
  intro i mi j mj b e
  by_contra h
  obtain ⟨c,mc,nc,f,a⟩ := v.low mi mj b e h
  have ec := f.on.symm.trans (b.on.trans e)
  rcases middle_boundary mc nc with t|t
  · subst c
    exact n (Or.inl ⟨ec,a⟩)
  obtain rfl := mem_singleton_iff.mp t
  rcases rd.eq_or_lt with z|z
  · exact n (Or.inr ⟨z,ec,a⟩)
  have lo : l < c := mi.1.trans mi.2
  exact u _ ⟨lo,z⟩ _ mj f ec (Or.inr (by simpa only [orients_not,plus_neg] using a.plus))

theorem LeftCover.ordered (h : LeftCover J K p t m k w L l r d R)
    (mi : i ∈ Ioo l d) (mj : j ∈ Ioo (p-1) l) : Ordered j l i d p :=
  ⟨mj.2,mi.1,mi.2,h.finish.trans_lt h.target.rp,sub_lt_iff_lt_add.mp mj.1⟩

theorem LeftCover.extend (h : LeftCover J K p t m k w L l r d R) :
    Ico L l ⊆ Ioo (p-1) l :=
  fun _ a => ⟨(sub_lt_iff_lt_add.mpr h.target.pl).trans_le a.1,a.2⟩

theorem LeftCover.off (h : LeftCover J K p t m k w L l r d R)
    (ne : ordinate J K p l ≠ k) :
    CanMoveWing J K p k (Ioo l r) (Ico L l) := by
  have z (i) (mi : i ∈ Ioo l d) (j) (mj : j ∈ Ico L l)
      (b : Bond J K p j i) (e : ordinate J K p i = k) :=
    toward_other h.survey h.target (show BPair J K p m l d from
      ⟨h.gap.trans_le h.reach,h.active⟩) h.finish (Ico_subset_Icc_self mj) mi b h.signed e ne
  have rule : ∃ s, OpenRule J K p k (Ioo l d) (Ico L l) s := by
    rcases ne.lt_or_gt with g|g
    · exact ⟨false,fun i u j v b e a => z i u j v b e (Or.inr ⟨sub_neg.mpr g,a⟩)⟩
    exact ⟨true,fun i u j v b e a => z i u j v b e (Or.inl ⟨sub_pos.mpr g,a⟩)⟩
  obtain ⟨s,u⟩ := rule
  by_contra no
  rcases u.reach h.reach no with a|⟨rfl,y,_⟩
  · exact ne a.1
  exact ne (h.active.bond.on.symm.trans y)

theorem Initial.quiet_right (u : Initial (orients s h) l d) (a : ¬ Plus (orients s h) l) :
    ∀ b, ¬ Facing (orients b h) (Ioo l r) l := by
  intro b f
  have z := initial_flat_tail u a
  obtain ⟨x,lx,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp z
  obtain ⟨q,⟨m,v⟩,n⟩ := (f.and_eventually (Iio_mem_nhds lx)).exists
  have y := (orients_zero _ _ _).mp (j (show q ∈ Ioo l x from ⟨m.1,n⟩))
  exact v.ne' ((orients_zero _ _ _).mpr y)

end
end Tame.Level

end
