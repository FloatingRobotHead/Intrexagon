module

public import Intrexagon.ShortChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T V S : Set ℝ}

def rightLow (J : Camera) (K : Knot) (p l r R : ℝ) (V : Set ℝ) :=
  {j ∈ Ioc r R | ordinate J K p j ∉ V ∧ ∃ i ∈ Ioo l r, Bond J K p j i}

def leftHigh (J : Camera) (K : Knot) (p L l r : ℝ) (V : Set ℝ) :=
  {i ∈ Ioo l r | ordinate J K p i ∉ V ∧ ∃ j ∈ Ico L l, Bond J K p j i}

def fixedLeft (f : ℝ → Strip) (L l : ℝ) (V : Set ℝ) :=
  planes V ∪ f '' Icc L l

theorem GermSign.restrict {E B : Set Flow.Times} (h : GermSign f E i s)
    (a : B ⊆ E) : safeSign f B i (weight s) :=
  fun j m e => (h.safe j (closure_mono a m) e).mono fun _ b v => b (a v)

theorem signs_of_weight {E : Set Flow.Times} (h : ∀ T ⊆ S, IsPreconnected T →
    T.Nonempty → ∃ s, ∀ i ∈ T, safeSign f E i (weight s)) : groupSigns f E S := by
  intro T m c
  rcases T.eq_empty_or_nonempty with rfl|w
  · exact .inl (by simp)
  obtain ⟨s,v⟩ := h T m c w
  cases s
  · exact .inr v
  exact .inl v

variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.right_groups (cut : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) :
    groupSigns (Chord.image J K p)
      (reversedTests (Chord.image J K p) (Ioo l r) (wings L l r R)) (rightLow J K p l r R V) := by
  apply signs_of_weight
  rintro T sub c ⟨j,mj⟩
  have ext (y) (my : y ∈ T) : ordinate J K p y ∈ extrema (ordinate J K p) := by
    obtain ⟨w,n,i,mi,b⟩ := sub my
    rw [b.on] at n ⊢
    exact (q.right_rule mi w).extreme b (sg _ n)
  have on := one_value c (fun _ my => q.ranks.live _
    (q.ranks.tk.last (Or.inr (sub my).1))) ext mj
  obtain ⟨_,nv,i,mi,b⟩ := sub mj
  obtain ⟨s,_,move⟩ := q.right_free mi b.on.symm ⟨sg _ nv,.inr (ext _ mj)⟩
    (fun e => nv (e ▸ cut))
  refine ⟨!s,?_⟩
  intro y my
  obtain ⟨u,_,x,mx,z⟩ := sub my
  have low := move _ mx _ u z (z.on.symm.trans (on _ my))
  exact (low.germ q.ranks (Or.inr u) (on _ my)).restrict subset_union_right

theorem ShortFrame.lower_right (cut : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) (cl : IsClosed V) (pos : 0 < δ) :
    ∃ M, LowPartial M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      (rightLow J K p l r R V) (fixedLeft (Chord.image J K p) L l V) δ := by
  have sub : Icc L l ⊆ Icc L R := Icc_subset_Icc le_rfl (q.frame.gap.trans q.frame.right).le
  have cf := (closed_planes cl).union
    (isCompact_Icc.image_of_continuousOn (q.frame.cont.mono sub)).isClosed
  refine q.ranks.tk.low_motion cf pos (fun _ h => q.ranks.tk.last (.inr h.1)) ?_
    (q.right_groups cut sg)
  rintro j ⟨w,n,_⟩
  refine ⟨q.ranks.back j (.inr w),?_⟩
  rintro (v|⟨i,mi,e⟩)
  · exact n v
  exact (mi.2.trans_lt (q.frame.gap.trans w.1)).ne
    (q.frame.inj (sub mi) (q.ranks.tk.last (.inr w)) e)

end
end Tame.Level

end
