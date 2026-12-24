module

public import Intrexagon.RightChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}

variable {G : Set Bool}

def Eligible (J : Camera) (K : Knot) (p l t r i : ℝ) :=
  t < i ∨ proj J K p i ≠ proj J K p l ∨ proj J K p l = proj J K p r

def ChosenHigh (J : Camera) (K : Knot) (p l t r : ℝ) (α : Bool) (d : ℝ → Option Bool)
    (G : Set Bool) (i _j : ℝ) :=
  Eligible J K p l t r i ∧ ∃ s ∈ G, Assigned t α d i s

open scoped Classical in
def highDuty (J : Camera) (K : Knot) (p l t r : ℝ) (α : Bool) (d : ℝ → Option Bool)
    (G : Set Bool) (x : ℝ) : Option Bool :=
  if x ∈ Ioo l r ∧ ChosenHigh J K p l t r α d G x x then
    if x < t then some α else d x
  else none

theorem Eligible.near (u : Eligible J K p l t r i) (hi : front J K p i) :
    ∀ᶠ x in 𝓝 i, Eligible J K p l t r x := by
  rcases u with h|h|h
  · filter_upwards [Ioi_mem_nhds h] with x g using .inl g
  · exact ((view_ct hi).eventually_ne h).mono fun _ y => .inr (.inl y)
  exact Eventually.of_forall fun _ => .inr (.inr h)

theorem highDuty_off (n : i ∉ Ioo l r ∨ ¬ ChosenHigh J K p l t r α duty G i j) :
    highDuty J K p l t r α duty G i = none := by
  apply ite_eq_right
  exact fun a => n.elim (fun h => h a.1) (fun h => h a.2)

theorem highDuty_out (mj : j ∈ wings L l r R) :
    highDuty J K p l t r α duty G j = none :=
  highDuty_off (j := j) (.inl fun n => mj.elim (fun m => m.2.not_gt n.1) (fun m => m.1.not_gt n.2))

theorem highDuty_agrees (u : Assigned t α duty i s) :
    highDuty J K p l t r α duty G i ≠ some (!s) := by
  unfold highDuty
  split
  · rcases u with ⟨it,rfl⟩|⟨ti,e⟩
    · simp [it]
    simp [ti.not_gt,e]
  simp

theorem highDuty_none (u : Assigned t α duty i s) (a : s ∉ G) :
    highDuty J K p l t r α duty G i = none := by
  apply highDuty_off (j := i)
  right
  rintro ⟨_,b,mb,q⟩
  exact a (u.unique q ▸ mb)

theorem highDuty_set (mi : i ∈ Ioo l r) (e : Eligible J K p l t r i)
    (u : Assigned t α duty i s) (ms : s ∈ G) :
    highDuty J K p l t r α duty G i = some s := by
  unfold highDuty
  rw [ite_eq_left (show i ∈ Ioo l r ∧ ChosenHigh J K p l t r α duty G i i from ⟨mi,e,s,ms,u⟩)]
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · exact ite_eq_left it
  rwa [ite_eq_right ti.not_gt]

theorem MiddleLabels.local_sign (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k) (u : Assigned t α duty i s) :
    ∀ᶠ x in 𝓝 i, Assigned t α duty x s := by
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · filter_upwards [Iio_mem_nhds it] with x n using .inl ⟨n,rfl⟩
  filter_upwards [Ioi_mem_nhds ti,(v.late.get ⟨ti,mi.2⟩ e h).1] with x n z using .inr ⟨n,z⟩

theorem highDuty_near (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (hi : front J K p i) (e : ordinate J K p i = k)
    (z : Eligible J K p l t r i) (u : Assigned t α duty i s) (ms : s ∈ G) :
    ∀ᶠ x in 𝓝 i, highDuty J K p l t r α duty G x = some s := by
  filter_upwards [isOpen_Ioo.mem_nhds mi,z.near hi,v.local_sign mi e u] with x h q a
  exact highDuty_set h q a ms

theorem highDuty_early (it : i < t) :
    ∀ᶠ x in 𝓝 i, x ∈ Ioo l r → highDuty J K p l t r α duty G x ≠ some (!α) := by
  filter_upwards [Iio_mem_nhds it] with x h _ using highDuty_agrees (.inl ⟨h,rfl⟩)

end
end Tame.Level

end
