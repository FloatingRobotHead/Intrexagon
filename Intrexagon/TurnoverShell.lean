module

public import Intrexagon.TurnoverCoord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x : R3} {r t u h b : ℝ}

def ring (r : ℝ) := {x : R3 | r ≤ ‖x‖ ∧ ‖x‖ ≤ r⁻¹}
def index (r : ℝ) := r⁻¹ ^ 2
def outer (r : ℝ) (x : R3) := alter (index r) (r⁻¹-‖x‖) x
def reverse (r : ℝ) (x : R3) := alter (index r)⁻¹ (‖x‖-r) (outer r x)

theorem ip (p : 0 < r) : 0 < index r := by unfold index; positivity

theorem index_eq (p : 0 < r) : index r * r = r⁻¹ := by
  rw [index,sq,mul_assoc,inv_mul_cancel₀ p.ne',mul_one]

theorem top (p : 0 < r) (m : r ≤ t) (n : t ≤ r⁻¹) :
    clip (index r) (r⁻¹-t) t = r⁻¹ := by
  have h := mul_le_mul_of_nonneg_left m (ip p).le
  rw [index_eq p] at h
  rw [clip,add_sub_cancel,min_eq_left h,max_eq_right ((sub_le_self _ (sub_nonneg.mpr n)).trans n)]

theorem outer_norm (p : 0 < r) (m : x ∈ ring r) : ‖outer r x‖ = r⁻¹ := by
  rw [outer,change_norm (ip p) (sub_nonneg.mpr m.2),top p m.1 m.2]

theorem reverse_bounds (m : x ∈ ring r) :
    r ≤ r⁻¹-(‖x‖-r) ∧ r⁻¹-(‖x‖-r) ≤ r⁻¹ :=
  ⟨le_sub_comm.mpr (sub_le_sub_right m.2 _),sub_le_self _ (sub_nonneg.mpr m.1)⟩

theorem reverse_norm (p : 0 < r) (m : x ∈ ring r) : ‖reverse r x‖ = r⁻¹-(‖x‖-r) := by
  obtain ⟨l,u⟩ := reverse_bounds m
  rw [reverse,change_norm (inv_pos.mpr (ip p)) (sub_nonneg.mpr m.1),outer_norm p m]
  have b := clip_back (ip p) (sub_nonneg.mpr u) (r⁻¹-(‖x‖-r))
  rwa [top p l u,sub_sub_cancel] at b

theorem reverse_mem (p : 0 < r) (m : x ∈ ring r) : reverse r x ∈ ring r := by
  change r ≤ ‖reverse r x‖ ∧ ‖reverse r x‖ ≤ r⁻¹
  rw [reverse_norm p m]
  exact reverse_bounds m

theorem inv (p : 0 < r) (m : x ∈ ring r) : reverse r (reverse r x) = x := by
  have e := change_back (inv_pos.mpr (ip p)) (sub_nonneg.mpr m.1) (outer r x)
  rw [inv_inv] at e
  have s : outer r (reverse r x) = outer r x := by
    rw [outer,reverse_norm p m,sub_sub_cancel]
    exact e
  rw [reverse,reverse_norm p m,s,sub_sub,sub_add_cancel]
  exact change_back (ip p) (sub_nonneg.mpr m.2) x

theorem rev_form (r : ℝ) : Form univ (reverse r) := by
  have w := Writes.ident (univ : Set R3) id
  exact change_form _ (w.norm3.sub (Writes.const _ id _))
    (change_form _ ((Writes.const _ id _).sub w.norm3) w)

theorem rev_cont (r : ℝ) : Continuous (reverse r) := by
  have u : Continuous (outer r) := change_cont (index r)
    (continuous_const.sub continuous_norm) continuous_id
  exact change_cont _ (continuous_norm.sub continuous_const) u

end
end Tame.Turnover

end
