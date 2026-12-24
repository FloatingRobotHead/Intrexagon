module

public import Intrexagon.TipCeiling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

structure Ladder (f : ℝ → Strip) (D : Set ℝ) (b z : ℝ) where
  level : ℕ → ℝ
  top : level 0 = z
  anti : StrictAnti level
  above : ∀ n, (f b).1 < level n
  limit : Tendsto level atTop (𝓝 (f b).1)
  free : ∀ n, MissHeight f D (f b).2 (level n)

variable {A b C e i j l r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem Site.free_dense (h : Site f A b C P Q F) (u : Z) :
    Dense {x | MissHeight f (Icc A C) u x} :=
  (h.thin u).gaps h.tk.comp h.tk.cont h.tk.inj

theorem free_dense (h : HalfFrame f A b C e P Q F) (u : Z) :
    Dense {x | MissHeight f (Icc A C) u x} := (site h).free_dense u

theorem ladder (h : Site f A b C P Q F) (k : Ceiling f A b C P Q F z) :
    Nonempty (Ladder f (Icc A C) b z) := by
  obtain ⟨a,s,m,t⟩ := (h.free_dense (f b).2).exists_seq_strictAnti_tendsto_of_lt k.high
  let v : ℕ → ℝ
    | 0 => z
    | n+1 => a n
  refine ⟨v,rfl,strictAnti_nat_of_succ_lt (fun n => ?_),?_,
    (tendsto_add_atTop_iff_nat 1).mp t,?_⟩
  · cases n with
    | zero => exact (m 0).1.2
    | succ n => exact s (Nat.lt_succ_self n)
  · rintro (_|n)
    · exact k.high
    exact (m n).1.1
  rintro (_|n)
  · exact k.free
  exact (m n).2

def band (l r : ℝ) : Set Strip := {x | x.1 ∈ Ioo l r}

namespace Ladder
variable (d : Ladder f D b z)

def bands (n : ℕ) := band (d.level (n+1)) (d.level n)

theorem disjoint : Pairwise (Function.onFun Disjoint d.bands) := by
  have far {i j : ℕ} (lt : i < j) : Disjoint (d.bands i) (d.bands j) :=
    disjoint_left.mpr fun _ a b => a.1.not_ge (b.2.le.trans (d.anti.antitone lt))
  intro i j ne
  exact ne.lt_or_gt.elim far (fun l => (far l).symm)

theorem cap (n : ℕ) : d.level n ≤ z :=
  (d.anti.antitone (Nat.zero_le n)).trans_eq d.top

theorem cover (mi : i ∈ D) (u : (f i).2 = (f b).2) (l : (f b).1 < (f i).1)
    (r : (f i).1 < z) : ∃ n, f i ∈ d.bands n := by
  have hit : ∃ n, d.level n < (f i).1 := (d.limit.eventually (gt_mem_nhds l)).exists
  have y := Nat.find_spec hit
  have w := fun n => Nat.find_min hit (m := n)
  generalize hn : Nat.find hit = n at *
  cases n with
  | zero => rw [d.top] at y; exact (r.not_ge y.le).elim
  | succ n => exact ⟨n,y,(le_of_not_gt (w n (Nat.lt_succ_self n))).lt_of_ne (d.free n i mi u)⟩

end Ladder

end
end Tame.Tip

end
