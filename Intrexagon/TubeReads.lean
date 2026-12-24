module

public import Intrexagon.TubeWinding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O A B L R P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {f g : R3 → R3} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {R : Domain → Sphere}

theorem Trim.winding (q : Trim K H S I O L P a b d e M) (p : Solid H R L O d e s) :
    ∃ w, Reads K R w := by
  obtain ⟨x,m,y,n,l,r,g,h⟩ := q.endpoints p
  let F := R ∘ east
  let G := R ∘ west
  let f := invFunOn F box ∘ onK K
  let k := invFunOn G box ∘ onK K
  have A : Fit F box (closure L) := p.parts.first.full
  have B : Fit G box (closure O) := p.parts.second.full
  have ca := q.small.closed_arc
  have cb := q.old.swap.closed_arc
  have a₀ : f a = (1,x) := by
    unfold f
    rw [comp_apply,← l]
    exact A.left (cube_box (top_mem (inner_slab m)))
  have a₁ : f b = (-1,y) := by
    unfold f
    rw [comp_apply,← g]
    exact A.left (cube_box (bottom_mem (inner_slab n)))
  have b₀ : k b = (-1,y) := by
    unfold k
    rw [comp_apply,← h]
    exact B.left (cube_box (bottom_mem (inner_slab n)))
  have b₁ : k (a+1) = (1,x) := by
    unfold k
    rw [comp_apply,period,← r]
    exact B.left (cube_box (top_mem (inner_slab m)))
  let v (t : ℝ) := if t ≤ b then rate (f t) else back (k t)
  have av : EqOn v (rate ∘ f) (Icc a b) := fun _ u => ite_eq_left u.2
  have bv : EqOn v (back ∘ k) (Icc b (a+1)) := by
    intro t i
    rcases i.1.eq_or_lt with e|e
    · rw [← e]
      norm_num [v,a₁,b₀,rate,back]
    exact ite_eq_right e.not_ge
  have ka := isCompact_closedBall (0:R3) 1
  have af : ContinuousOn f (Icc a b) :=
    (A.inverse ka).cont.comp (onK_cont K).continuousOn ca
  have bf : ContinuousOn k (Icc b (a+1)) :=
    (B.inverse ka).cont.comp (onK_cont K).continuousOn cb
  have u := Icc_union_Icc_eq_Icc q.old.lt.le q.old.short.le
  have c : ContinuousOn v (Icc a (a+1)) := by
    rw [← u]
    have t : Continuous rate := by unfold rate; fun_prop
    have w : Continuous back := by unfold back; fun_prop
    exact ((t.comp_continuousOn af).congr av).union_of_isClosed
      ((w.comp_continuousOn bf).congr bv) isClosed_Icc isClosed_Icc
  apply reads_period (R := R) c
  · rw [av (left_mem_Icc.mpr q.old.lt.le),bv (right_mem_Icc.mpr q.old.short.le)]
    norm_num [a₀,b₁,back,rate]
  · intro t i
    rw [← u] at i
    rcases i with j|j
    · rw [av j]
      change ‖(f t).2‖ < 1
      rcases j.1.eq_or_lt with e|e
      · rw [← e,a₀]; exact inner_iff.mp m
      rcases j.2.eq_or_lt with w|w
      · rw [w,a₁]; exact inner_iff.mp n
      exact inner_iff.mp (core_iff.mp
        (in_core p.parts.first (q.small.arc (show t ∈ Ioo a b from ⟨e,w⟩)))).2
    rw [bv j]
    change ‖(k t).2‖ < 1
    rcases j.1.eq_or_lt with e|e
    · rw [← e,b₀]; exact inner_iff.mp n
    rcases j.2.eq_or_lt with w|w
    · rw [w,b₁]; exact inner_iff.mp m
    exact inner_iff.mp (core_iff.mp
      (in_core p.parts.second (q.old.rest (show t ∈ Ioo b (a+1) from ⟨e,w⟩)))).2
  intro t i
  rw [← u] at i
  rcases i with j|j
  · rw [av j]
    exact A.right (ca j)
  rw [bv j]
  exact B.right (cb j)

end
end Tame.Subdivision

end
