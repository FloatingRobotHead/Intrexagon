module

public import Intrexagon.ShortFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {T : Set ℝ}
variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.late (c : IsPreconnected T) (sg : Signed m k)
    (inside : T ⊆ Ioo t r) (e : ∀ i ∈ T, ordinate J K p i = k)
    (gap : ∀ i ∈ T, NonflatGap (level J K p k) l i) :
    ∃ s, MissingSign J K p k s T (Icc L l) ∧
      ∀ i ∈ T, FinalSign J K p k s l i := by
  have zero (i) (mi : i ∈ T) := (q.tgt.live _ (q.frame.pieces.first
    ⟨q.lt.trans (inside mi).1,(inside mi).2⟩)).level_iff.mpr (e _ mi)
  obtain ⟨s,y⟩ := level_final c zero gap
  exact ⟨s,fun i mi j mj b n => q.noF _ mj _ (inside mi)
    (((y i mi).extend mj.2).force sg b (e _ mi) n),y⟩

theorem ShortFrame.early (sg : Signed m k) (u : ordinate J K p l ≠ k)
    (inside : T ⊆ Ioo l t) (e : ∀ i ∈ T, ordinate J K p i = k) :
    ∃ s, MissingSign J K p k s T (Icc L l) := by
  rcases q.left with ⟨d,md,g⟩|z
  · have b : BPair J K p m l d := ⟨q.lt.trans_le md.1,g⟩
    have a (i) (mi : i ∈ T) (j) (mj : j ∈ Icc L l) (f : Bond J K p j i) :=
      toward_other q.sur q.tgt b (md.2.trans q.frame.right).le mj
        ⟨(inside mi).1,(inside mi).2.trans_le md.1⟩ f sg (e _ mi) u
    rcases u.lt_or_gt with n|n
    · exact ⟨false,fun i mi j mj f h => a i mi j mj f (Or.inr ⟨sub_neg.mpr n,h⟩)⟩
    exact ⟨true,fun i mi j mj f h => a i mi j mj f (Or.inl ⟨sub_pos.mpr n,h⟩)⟩
  have zero (i) (mi : i ∈ Ioo L t) : ordinate J K p i = 0 := by
    change alt J K p i * signal J K p i = 0
    rw [z i mi,mul_zero]
  refine ⟨true,fun i mi => ?_⟩
  exact (u ((zero _ ⟨q.frame.left,q.lt⟩).trans
    ((zero _ ⟨q.frame.left.trans (inside mi).1,(inside mi).2⟩).symm.trans (e _ mi)))).elim

theorem ShortFrame.left_choice (c : IsPreconnected T) (sg : Signed m k)
    (u : ordinate J K p l ≠ k) (inside : T ⊆ Ioo l r)
    (e : ∀ i ∈ T, ordinate J K p i = k) (out : t ∉ T) :
    ∃ s, MissingSign J K p k s T (Icc L l) := by
  by_cases late : T ⊆ Ioo t r
  · obtain ⟨s,h,_⟩ := q.late c sg late e fun _ mi => gap_left_of_level
      (q.tgt.live _ (q.frame.middle (left_mem_Icc.mpr q.frame.gap.le))) (inside mi).1 u
    exact ⟨s,h⟩
  obtain ⟨i,mi,n⟩ := not_subset.mp late
  have it : i ≤ t := le_of_not_gt fun b => n ⟨b,(inside mi).2⟩
  apply q.early sg u _ e
  exact fun _ mj => ⟨(inside mj).1,lt_of_not_ge fun tj =>
    out (c.ordConnected.out mi mj ⟨it,tj⟩)⟩

theorem ShortFrame.left_extreme (mi : i ∈ Ioo l r) (mj : j ∈ Icc L l)
    (b : Bond J K p j i) (sg : Signed m (ordinate J K p i))
    (u : ordinate J K p l ≠ ordinate J K p i) (n : t ≠ i) :
    ordinate J K p i ∈ extrema (ordinate J K p) := by
  obtain ⟨s,x⟩ := q.left_choice (T := {i}) isPreconnected_singleton sg u
    (singleton_subset_iff.mpr mi) (by simp) (by simpa using n)
  by_contra c
  have f : Full (level J K p (ordinate J K p i)) j i :=
    full_of_both (nonextreme b.high rfl c)
  apply x i rfl j mj b
  cases s
  · exact f.2
  exact f.1

end
end Tame.Level

end
