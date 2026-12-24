module

public import Tame.KnotRay
public import Tame.Displacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set Filter Topology Displacement
noncomputable section
variable {K : Knot} {τ : ℝ}

theorem splice_sign {x y : ℝ} (e : K.curve x = K.curve y) (g : Space → ℝ) :
    upAt (fun u => g (K.curve u)) x ↔ upAt (fun u => g (K.curve u)) y := by
  simp only [upAt,mem_closure_iff_frequently]
  exact ⟨transfer_often (R := fun v => 0 < g v) e, transfer_often (R := fun v => 0 < g v) e.symm⟩

theorem splice_chord {z w : Base τ} (ht : 0 < τ)
    (h₁ : first K z = first K w) (h₂ : second K z = second K w) :
    z.2.val = w.2.val ∧
    (∀ t : Time, travel K (z,t) = travel K (w,t)) ∧
    (∀ r, progress (range K.curve) (secant K) z r =
      progress (range K.curve) (secant K) w r) := by
  have eq : K.curve (z.1.val + z.2.val) = K.curve (z.1.val + w.2.val) :=
    h₂.trans (splice_shift h₁ w.2.val).symm
  refine ⟨?_,fun t => splice_shift h₁ t.val,?_⟩
  · exact add_left_cancel (knot_eq_of_close K eq
      (by linarith [z.2.property.2,w.2.property.1])
      (by linarith [z.2.property.1,w.2.property.2]))
  intro r
  simp only [progress,secant,direction,h₁,h₂]

end
end Tame.Ray

end
