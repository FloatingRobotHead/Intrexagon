module

public import Intrexagon.CoverClosed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {a b c k x y z r : ℝ} {m : Mode} {g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u : Z}
variable {h : ℝ → ℝ}

variable {V : Set ℝ}

def planes (V : Set ℝ) := {a : Strip | a.2.2 ∈ V}

theorem closed_planes (c : IsClosed V) : IsClosed (planes V) :=
  c.preimage (continuous_snd.snd : Continuous (fun a : Strip => a.2.2))

structure Retains (M : Strip ≃ₜ Strip) (k : ℝ) : Prop where
  fixed : ∀ a : Strip, a.2.2 = k → M a = a
  up : ∀ a : Strip, k < a.2.2 → k < (M a).2.2
  down : ∀ a : Strip, a.2.2 < k → (M a).2.2 < k

theorem retains_of_small (sm : Stack.Small M δ) (fix : ∀ a : Strip, a.2.2 = k → M a = a) :
    Retains M k := by
  have pos : 0 < δ := dist_nonneg.trans_lt (sm 0)
  have cut (a : Strip) (e : (M a).2.2 = k) : a.2.2 = k := by
    have y := M.injective (fix (M a) e)
    exact (congrArg (fun x : Strip => x.2.2) y).symm.trans e
  have bound (a : Strip) : |(M a).2.2 - a.2.2| < δ := by
    have b := sm.snd a
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at b
    exact b.2
  refine ⟨fix,?_,?_⟩
  · rintro ⟨h,x,y⟩ (e : k < y)
    let g (u : ℝ) := (M (h,x,u)).2.2
    have c : Continuous g := (M.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).snd.snd
    have a : k < g (y+δ) := by
      have r : -δ < g (y+δ) - (y+δ) := (abs_lt.mp (bound (h,x,y+δ))).1
      linarith
    change k < g y
    by_contra! n
    obtain ⟨u,m,b⟩ := intermediate_value_Icc (le_add_of_nonneg_right pos.le)
      c.continuousOn (show k ∈ Icc (g y) (g (y+δ)) from ⟨n,a.le⟩)
    exact (e.trans_le m.1).ne' (cut (h,x,u) b)
  rintro ⟨h,x,y⟩ (e : y < k)
  let g (u : ℝ) := (M (h,x,u)).2.2
  have c : Continuous g := (M.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).snd.snd
  have a : g (y-δ) < k := by
    have r : g (y-δ) - (y-δ) < δ := (abs_lt.mp (bound (h,x,y-δ))).2
    linarith
  change g y < k
  by_contra! n
  obtain ⟨u,m,b⟩ := intermediate_value_Icc (sub_le_self y pos.le)
    c.continuousOn (show k ∈ Icc (g (y-δ)) (g y) from ⟨a.le,n⟩)
  exact (m.2.trans_lt e).ne (cut (h,x,u) b)

theorem Retains.iff (h : Retains M k) (a : Strip) : (M a).2.2 = k ↔ a.2.2 = k := by
  constructor
  · intro z
    exact le_antisymm (le_of_not_gt fun lt => (h.up a lt).ne' z)
      (le_of_not_gt fun lt => (h.down a lt).ne z)
  intro z
  rw [h.fixed a z,z]

theorem Retains.nonneg (h : Retains M k) (a : Strip) (e : k ≤ a.2.2) :
    k ≤ (M a).2.2 := e.eq_or_lt.elim (fun g => ((h.iff a).mpr g.symm).symm.le)
      fun g => (h.up a g).le

theorem Retains.nonpos (h : Retains M k) (a : Strip) (e : a.2.2 ≤ k) :
    (M a).2.2 ≤ k := e.eq_or_lt.elim (fun g => ((h.iff a).mpr g).le)
      fun g => (h.down a g).le

end
end Tame.Level

end
