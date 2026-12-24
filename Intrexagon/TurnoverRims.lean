module

public import Intrexagon.TurnoverShell

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x y : R3} {r t u h a k : ℝ}
open WeakSakuma.Puncture

theorem alter_zero (k : ℝ) (x : R3) : alter k 0 x = x := by simp [alter,clip]

theorem low (p : 0 < r) (j : r ≤ r⁻¹) (e : ‖x‖ = r) :
    reverse r x = invAt 0 x := by
  have u : 1 ≤ index r := by
    apply (mul_le_mul_iff_left₀ p).mp
    rw [one_mul,index_eq p]; exact j
  have c (t : ℝ) (m : |t| ≤ r) : clip (index r) (r⁻¹-r) t = index r * t := by
    have h := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr u)
    rw [sub_mul _ _ r,one_mul,index_eq p] at h
    have l : |(index r-1)*t| ≤ r⁻¹-r := by rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr u)]; exact h
    rw [sub_mul,one_mul,abs_le] at l
    rw [clip,min_eq_right (sub_le_iff_le_add'.mp l.2),
      max_eq_right (by rw [sub_eq_add_neg,add_comm]; exact le_sub_iff_add_le.mp l.1)]
  have m := e.le
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    max_le_iff,max_le_iff] at m
  rw [reverse,e,sub_self,alter_zero,outer,e,invAt,dist_zero_right,e,sub_zero,add_zero,alter,
      c _ m.1,c _ m.2.1,c _ m.2.2]
  rfl

theorem inv_norm (x : R3) : ‖invAt 0 x‖ = ‖x‖⁻¹ := by simpa using dist_invAt 0 x

theorem rim (p : 0 < r) (m : x ∈ ring r) (e : ‖x‖ = r ∨ ‖x‖ = r⁻¹) :
    reverse r x = invAt 0 x := by
  have j := m.1.trans m.2
  rcases e with t|t
  · exact low p j t
  have n : x ≠ 0 := norm_pos_iff.mp (p.trans_le m.1)
  have v : ‖invAt 0 x‖ = r := by rw [inv_norm,t,inv_inv]
  have a := low p j v
  rw [invAt_twice n] at a
  exact (congrArg (reverse r) a.symm).trans (inv p (show invAt 0 x ∈ ring r from ⟨v.ge,v.trans_le j⟩))

def shell (r : ℝ) : Set World := OnePoint.some '' ring r
theorem ring_compact (r : ℝ) : IsCompact (ring r) := by
  apply (isCompact_closedBall (0:R3) r⁻¹).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact fun _ h => mem_closedBall.mpr (by simpa using h.2)

theorem swap_ring (p : 0 < r) (x : World) (m : x ∈ shell r) :
    involution 0 x ∈ shell r := by
  obtain ⟨y,n,rfl⟩ := m
  have pos := p.trans_le n.1
  change swap (0:R3) y ∈ _
  rw [swap_of_ne (norm_pos_iff.mp pos)]
  apply mem_image_of_mem
  show r ≤ ‖invAt 0 y‖ ∧ ‖invAt 0 y‖ ≤ r⁻¹
  rw [inv_norm]
  exact ⟨(le_inv_comm₀ p pos).mpr n.2,inv_anti₀ p n.1⟩

end
end Tame.Turnover

end
