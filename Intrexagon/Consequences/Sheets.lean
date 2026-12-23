module

public import Intrexagon.Consequences.Turns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- The change from the first angle chart to the second is Rⁿ Sⁿ with n = ⌊3a − 2b⌋.
Changing the lift of a by one adds 3 to n. Changing b by one subtracts 2.
The orders of R and S make both changes compatible with relabeling. -/
namespace IndependentWeave
open Set Filter Topology
noncomputable section

abbrev P := Equiv.Perm (Fin 3)
def S : P := Equiv.swap 1 2
def R : P := Equiv.swap 0 1 * S
def step (i : Bool) := if i then R else S
def gate (n : ℤ) : P := R ^ n * S ^ n
lemma gate_shift (n i j : ℤ) :
    gate (n + 3*i - 2*j) * S ^ i = R ^ j * gate n := by
  have r : R ^ (3 : ℤ) = 1 := by norm_num [zpow_ofNat]; decide
  have s : S ^ (2 : ℤ) = 1 := by norm_num [zpow_ofNat]; decide
  have u : R ^ (n+3*i-2*j) = R^j * R^n := by
    rw [show n+3*i-2*j = j+n+3*(i-j) by ring,zpow_add,zpow_mul,r,one_zpow,mul_one,zpow_add]
  unfold gate
  rw [u,mul_assoc,← zpow_add S,show n+3*i-2*j+i = n+2*(2*i-j) by ring,
    zpow_add S,zpow_mul S,s,one_zpow,mul_one,mul_assoc]

def base (x : X) (i : Bool) := angle (coord i x)
def label (x : X) (i : Bool) (a : ℝ) : P :=
  step i ^ ⌊a - base x i⌋ *
    (if i then gate ⌊3 * base x false - 2 * base x true⌋ else 1)

lemma shift (x : X) (i : Bool) (a : ℝ) (n : ℤ) :
    label x i (a+n) = step i ^ n * label x i a := by
  unfold label
  rw [add_sub_right_comm,Int.floor_add_intCast,add_comm,zpow_add,mul_assoc]

lemma cross {x : X} {a b : ℝ} (p : region false x) (q : region true x)
    (u : E a = dir (coord false x)) (v : E b = dir (coord true x)) :
    label x true b = gate ⌊3*a-2*b⌋ * label x false a := by
  obtain ⟨i,rfl⟩ := turns (u.trans (angleDir (nonZ p)).symm)
  obtain ⟨j,rfl⟩ := turns (v.trans (angleDir (nonZ q)).symm)
  change label x true (base x true + ↑j) = gate ⌊3*(base x false+↑i)-2*(base x true+↑j)⌋ *
    label x false (base x false + ↑i)
  rw [shift,shift,show 3*(base x false+↑i)-2*(base x true+↑j) =
    3*base x false-2*base x true+↑(3*i-2*j : ℤ) by push_cast; ring,
    Int.floor_add_intCast,← add_sub_assoc]
  simp [label,step,gate_shift]

def valid (x : X) (i : Bool) (a : ℝ) := region i x ∧ E a = dir (coord i x)
lemma stable {Y : Type} [TopologicalSpace Y] {g : Y → X} {t : Y}
    {i j : Bool} {a b : Y → ℝ} (ca : ContinuousAt a t) (cb : ContinuousAt b t)
    (va : ∀ᶠ y in 𝓝 t, valid (g y) i (a y)) (vb : ∀ᶠ y in 𝓝 t, valid (g y) j (b y)) :
    ∀ᶠ y in 𝓝 t, label (g y) j (b y) * (label (g y) i (a y))⁻¹ =
      label (g t) j (b t) * (label (g t) i (a t))⁻¹ := by
  have same {i} (va : ∀ᶠ y in 𝓝 t, valid (g y) i (a y))
      (vb : ∀ᶠ y in 𝓝 t, valid (g y) i (b y)) :
      ∀ᶠ y in 𝓝 t, label (g y) i (b y) * (label (g y) i (a y))⁻¹ =
        label (g t) i (b t) * (label (g t) i (a t))⁻¹ := by
    obtain ⟨n,h⟩ := turns (vb.self_of_nhds.2.trans va.self_of_nhds.2.symm)
    have ht : b t - a t ∈ Ioo ((n:ℝ)-1) (n+1) := ⟨by linarith,by linarith⟩
    filter_upwards [va,vb,(cb.sub ca).eventually (isOpen_Ioo.mem_nhds ht)] with y v w hy
    obtain ⟨m,e⟩ := turns (w.2.trans v.2.symm)
    change b y - a y ∈ Ioo _ _ at hy
    have mn : n-1 < m ∧ m < n+1 := by
      rw [e,add_sub_cancel_left] at hy
      exact_mod_cast (show (n:ℝ)-1 < m ∧ (m:ℝ) < n+1 from hy)
    have eq : m = n := by omega
    rw [e,h,eq,shift,shift,mul_inv_cancel_right,mul_inv_cancel_right]
  have diff {a b : Y → ℝ} (ca : ContinuousAt a t) (cb : ContinuousAt b t)
      (va : ∀ᶠ y in 𝓝 t, valid (g y) false (a y)) (vb : ∀ᶠ y in 𝓝 t, valid (g y) true (b y)) :
      ∀ᶠ y in 𝓝 t, label (g y) true (b y) * (label (g y) false (a y))⁻¹ =
        label (g t) true (b t) * (label (g t) false (a t))⁻¹ := by
    obtain ⟨p,u⟩ := va.self_of_nhds
    obtain ⟨q,v⟩ := vb.self_of_nhds
    have ct : ContinuousAt (fun y => 3*a y-2*b y) t := (ca.const_mul _).sub (cb.const_mul _)
    filter_upwards [va,vb,locallyFloor ct (seam p q u v)] with y r s h
    rw [cross p q u v,cross r.1 s.1 r.2 s.2,h,mul_inv_cancel_right,mul_inv_cancel_right]
  cases i <;> cases j
  · exact same va vb
  · exact diff ca cb va vb
  · filter_upwards [diff cb ca vb va] with y e
    simpa using congrArg Inv.inv e
  exact same va vb

end
