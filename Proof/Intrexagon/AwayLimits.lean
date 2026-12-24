module

public import Intrexagon.AwayRight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b i j k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}

abbrev RightPass (J : Camera) (K : Knot) (p L l r R : ℝ) (V : Set ℝ) (δ : ℝ)
    (M : Strip ≃ₜ Strip) :=
  LowPartial M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
    (rightLow J K p l r R V) (fixedLeft (Chord.image J K p) L l V) δ

theorem RightPass.left (g : RightPass J K p L l r R V δ M) (mj : j ∈ Icc L l) :
    M (Chord.image J K p j) = Chord.image J K p j :=
  g.fixed (.inr (mem_image_of_mem _ mj))

theorem RightPass.middle (g : RightPass J K p L l r R V δ M) (mi : i ∈ Ioo l r) :
    M (Chord.image J K p i) = Chord.image J K p i :=
  g.lock (subset_closure mi)

theorem RightPass.keeps (g : RightPass J K p L l r R V δ M) (e : ordinate J K p i ∈ V) :
    M (Chord.image J K p i) = Chord.image J K p i :=
  g.fixed (.inl e)

variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.limit_left (g : RightPass J K p L l r R V δ M)
    (cut : ordinate J K p r ∈ V) (mi : i ∈ Ioo l r) (y : ordinate J K p i ∉ V)
    (mj : j ∈ closure (wings L l r R))
    (z : (M (Chord.image J K p j)).1 < (M (Chord.image J K p i)).1)
    (e : (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2) :
    j ∈ Icc L l ∧ Bond J K p j i := by
  have hi := q.ranks.live _ (q.ranks.tk.first mi)
  have hj := q.ranks.live _ (q.frame.exterior (closed_wings mj))
  have b (a : M (Chord.image J K p j) = Chord.image J K p j) : Bond J K p j i := by
    rw [a,g.middle mi] at z e
    exact ⟨hj,hi,e.symm,z⟩
  rcases closed_wings mj with x|x
  · exact ⟨x,b (g.left x)⟩
  rcases x.1.eq_or_lt with eq|lt
  · subst j
    exact (y ((b (g.keeps cut)).on ▸ cut)).elim
  have a : j ∈ Ioc r R := ⟨lt,x.2⟩
  obtain ⟨f,n⟩ := g.remains _ mi _ (.inr a) z e
  exact (n ⟨a,fun u => y ((b f).on ▸ u),i,mi,b f⟩).elim

theorem ShortFrame.safe_left (g : RightPass J K p L l r R V δ M)
    (cut : ordinate J K p r ∈ V) (mi : i ∈ Ioo l r) (y : ordinate J K p i ∉ V)
    (miss : ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i) :
    safeSign (M ∘ Chord.image J K p)
      (tests (M ∘ Chord.image J K p) (Ioo l r) (wings L l r R)) i (weight s) := by
  apply (q.ranks.tk.mapped M).safe (q.ranks.apart _ mi)
  intro j mj z e
  obtain ⟨x,b⟩ := q.limit_left g cut mi y mj z e
  obtain ⟨a,u⟩ := not_or.mp (miss _ x b)
  have hi : ∀ᶠ x in 𝓝 i, 0 ≤ orients s (level J K p k) x :=
    (not_frequently.mp u).mono fun _ n => not_lt.mp n
  have lo : ∀ᶠ x in 𝓝 j, orients s (level J K p k) x ≤ 0 ∧ x < r :=
    ((not_frequently.mp a).mono fun _ n => not_lt.mp n).and
      (gt_mem_nhds (x.2.trans_lt q.frame.gap))
  filter_upwards [hi.prod_nhds lo,oriented_bound b.high b.low k s] with w h r0 test
  have left := test.2.1.resolve_right fun v => h.2.2.not_gt v.1
  rw [Function.comp_apply,Function.comp_apply,g.middle test.1,g.left (Ico_subset_Icc_self left)]
  exact (r0 h.1 h.2.1).1

end
end Tame.Level

end
