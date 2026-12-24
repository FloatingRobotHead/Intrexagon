module

public import Intrexagon.LogClock
public import Intrexagon.DisjointMoves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow.Barriers
open Set Metric Filter Topology Turn Function
noncomputable section
variable {e : ℝ} (b : Barriers e) (u : Z)

def band : ℕ → Set ℝ
  | 0 => Ioi (b.r 0)
  | n+1 => Ioo (b.r (n+1)) (b.r n)

def shell (i : ℕ) : Set Strip := {x | dist x.2 u ∈ b.band i}

theorem lower {i : ℕ} {x : ℝ} (m : x ∈ b.band i) : b.r i < x := by
  cases i
  · exact m
  exact m.1

theorem order {i j : ℕ} (lt : i < j) {x : ℝ} (m : x ∈ b.band j) : x < b.r i := by
  cases j
  · omega
  rename_i j
  exact m.2.trans_le (b.anti.antitone (Nat.le_of_lt_succ lt))

theorem disjoint : Pairwise (Disjoint on b.shell u) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x hi hj
  rcases ne.lt_or_gt with h|h
  · exact (b.lower hi).not_ge (b.order h hj).le
  exact (b.lower hj).not_ge (b.order h hi).le

theorem covers {x : ℝ} (px : 0 < x) (ne : wave x ≠ e) : ∃ i, x ∈ b.band i := by
  have hit : ∃ n, b.r n < x := (b.zero.eventually (gt_mem_nhds px)).exists
  have m := Nat.find_spec hit
  have low := fun i => Nat.find_min hit (m := i)
  generalize hn : Nat.find hit = n at *
  cases n with
  | zero => exact ⟨0,m⟩
  | succ n =>
    have upper : x ≤ b.r n := le_of_not_gt (low n (Nat.lt_succ_self n))
    exact ⟨n+1,m,upper.lt_of_ne (fun eq => ne (eq ▸ b.stop n))⟩

def clip : ℕ → ℝ → ℝ
  | 0 => max (b.r 0)
  | n+1 => fun x => min (b.r n) (max (b.r (n+1)) x)

def localTime (i : ℕ) (p : Z) := wave (b.clip i (dist p u))

theorem inside {i : ℕ} {p : Z} (m : dist p u ∈ b.band i) :
    b.localTime u i p = wave (dist p u) := by
  cases i
  · rw [localTime,clip,max_eq_right (b.lower m).le]
  simp only [localTime,clip,max_eq_right m.1.le,min_eq_right m.2.le]

theorem outside {i : ℕ} {x : ℝ} (m : x ∉ b.band i) : wave (b.clip i x) = e := by
  cases i with
  | zero =>
    rw [clip,max_eq_left (le_of_not_gt m),b.stop]
  | succ i =>
    by_cases a : x ≤ b.r (i+1)
    · simp only [clip,max_eq_left a,min_eq_right (b.anti (Nat.lt_succ_self i)).le,b.stop]
    have bx := le_of_not_gt (fun l => m ⟨lt_of_not_ge a,l⟩)
    simp only [clip,min_eq_left (bx.trans (le_max_right _ _)),b.stop]

theorem profile (i : ℕ) : Profile u e (b.localTime u i) := by
  have h : Trim (b.clip i) := by
    cases i with
    | zero => exact trim_low (b.pos 0)
    | succ i => exact trim_high (b.pos (i+1)) (b.pos i)
  refine h.profile _ b.edge ?_ ?_ (b.pos i) (fun _ a => b.outside (fun m => (b.lower m).not_ge a))
  · cases i <;> simp only [clip] <;> fun_prop
  intro x
  cases i with
  | zero => exact (b.pos 0).trans_le (le_max_left _ _)
  | succ i => exact lt_min (b.pos _) ((b.pos _).trans_le (le_max_left _ _))

end
end Tame.Flow.Barriers

end
