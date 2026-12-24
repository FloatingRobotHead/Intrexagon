module

public import Intrexagon.AfterFirst

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {v : Z}
variable {h : ℝ → ℝ}
variable {θ : Bool}

variable {flag : Bool}

def Nearer (J : Camera) (K : Knot) (p l r x : ℝ) :=
  dist (proj J K p x) (proj J K p r) < dist (proj J K p x) (proj J K p l)

def OnRight (r : ℝ) (flag : Bool) (j : ℝ) := r < j ∧ flag = true

def LowTarget (J : Camera) (K : Knot) (p l r : ℝ) (flag : Bool) (_i j : ℝ) :=
  OnRight r flag j ∨ Nearer J K p l r j

open scoped Classical in
def lowDuty (J : Camera) (K : Knot) (p l r : ℝ) (flag θ : Bool) (x : ℝ) : Option Bool :=
  if OnRight r flag x then some (!(!θ)) else
  if (x < l ∨ r < x) ∧ Nearer J K p l r x then some (!θ) else none

theorem Nearer.near (v : Nearer J K p l r j) (hj : front J K p j) :
    ∀ᶠ x in 𝓝 j, Nearer J K p l r x := by
  have c := view_ct hj
  exact (c.dist continuousAt_const).eventually_lt (c.dist continuousAt_const) v

theorem Nearer.off (v : Nearer J K p l r j) : proj J K p j ≠ proj J K p l :=
  fun z => v.not_ge ((dist_eq_zero.mpr z).le.trans dist_nonneg)

theorem Nearer.right (diff : proj J K p l ≠ proj J K p r)
    (e : proj J K p j = proj J K p r) : Nearer J K p l r j := by
  unfold Nearer
  rw [e,dist_self]
  exact dist_pos.mpr diff.symm

theorem Nearer.away (diff : proj J K p l ≠ proj J K p r)
    (hj : front J K p j) (e : proj J K p j = proj J K p l) :
    ∀ᶠ x in 𝓝 j, ¬ Nearer J K p l r x :=
  ((Nearer.right diff.symm e).near hj).mono fun _ v => (show _ < _ from v).not_gt

theorem lowDuty_off (m : i ∈ Ioo l r) : lowDuty J K p l r flag θ i = none := by
  simp [lowDuty,OnRight,m.1.not_gt,m.2.not_gt]

theorem lowDuty_skip (n : ¬ LowTarget J K p l r flag i j) :
    lowDuty J K p l r flag θ j = none := by
  obtain ⟨h,v⟩ := not_or.mp n
  simp [lowDuty,h,v]

theorem lowDuty_all (z : OnRight r flag j) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x = some (!(!θ)) := by
  filter_upwards [Ioi_mem_nhds z.1] with x h
  exact ite_eq_left (show OnRight r flag x from ⟨h,z.2⟩)

theorem avoid_all (h : j < r ∨ flag = false) :
    ∀ᶠ x in 𝓝 j, ¬ OnRight r flag x := by
  rcases h with v|v
  · filter_upwards [Iio_mem_nhds v] with x a g using a.not_gt g.1
  exact Eventually.of_forall fun _ g => Bool.false_ne_true (v.symm.trans g.2)

theorem lowDuty_local (mj : j ∈ wings L l r R) (hj : front J K p j)
    (h : j < r ∨ flag = false) (v : Nearer J K p l r j) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x = some (!θ) := by
  have a : ∀ᶠ x in 𝓝 j, x < l ∨ r < x := by
    rcases mj with m|m
    · filter_upwards [Iio_mem_nhds m.2] with x y using .inl y
    filter_upwards [Ioi_mem_nhds m.1] with x y using .inr y
  filter_upwards [a,v.near hj,avoid_all h] with x b c d
  simp [lowDuty,b,c,d]

theorem lowDuty_compatible (h : j < r ∨ flag = false) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x ≠ some (!(!θ)) := by
  filter_upwards [avoid_all h] with x a
  unfold lowDuty
  rw [ite_eq_right a]
  split <;> simp

theorem lowDuty_preserves (diff : proj J K p l ≠ proj J K p r)
    (hj : front J K p j) (e : proj J K p j = proj J K p l)
    (h : j < r ∨ flag = false) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x = none := by
  filter_upwards [avoid_all h,Nearer.away diff hj e] with x a b
  exact lowDuty_skip (i := j) (not_or.mpr ⟨a,b⟩)

theorem remaining_side (mj : j ∈ wings L l r R) (lr : l < r)
    (n : ¬ OnRight r flag j) : j < r ∨ flag = false := by
  rcases mj with a|a
  · exact .inl (a.2.trans lr)
  exact .inr (Bool.eq_false_iff.mpr (fun f => n ⟨a.1,f⟩))

end
end Tame.Level

end
