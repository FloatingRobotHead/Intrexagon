module

public import Intrexagon.TurnoverWorld

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x y z : R3} {S : Set R3} {r t u h a b k : ℝ}
open WeakSakuma.Puncture

theorem enclose (k : IsCompact S) (n : x ∉ S) :
    ∃ r > 0, ∀ y ∈ S, y-x ∈ ring r := by
  obtain ⟨a,p,t⟩ := Metric.mem_nhds_iff.mp (k.isClosed.isOpen_compl.mem_nhds n)
  obtain ⟨b,w⟩ := k.isBounded.subset_closedBall x
  let u := max 1 b
  have j : 0 < u := zero_lt_one.trans_le (le_max_left _ _)
  let r := min a u⁻¹
  have v : 0 < r := lt_min p (inv_pos.mpr j)
  refine ⟨r,v,fun y h => ?_⟩
  have i : a ≤ dist y x := le_of_not_gt (fun m => t (mem_ball.mpr m) h)
  have m : b ≤ r⁻¹ := (le_max_right _ _).trans ((le_inv_comm₀ j v).mpr (min_le_right _ _))
  change r ≤ ‖y-x‖ ∧ ‖y-x‖ ≤ r⁻¹
  rw [← dist_eq_norm]
  exact ⟨(min_le_left _ _).trans i,(mem_closedBall.mp (w h)).trans m⟩

theorem move (k : IsCompact S) (n : x ∉ S) :
    ∃ (E : World ≃ₜ World) (g : R3 → R3), E ↑x = ∞ ∧ Form univ g ∧
      ∀ y ∈ S, E ↑y = ↑(g y) := by
  obtain ⟨r,p,j⟩ := enclose k n
  obtain ⟨E,z,w⟩ := ambient p
  let F := (Homeomorph.subRight x).onePointCongr.trans E
  let g (y : R3) := reverse r (y-x)
  have u := (Writes.ident (univ : Set R3) id).sub (Writes.const _ id x)
  have m : Form univ g := (rev_form r).comp u (mapsTo_univ _ _)
  refine ⟨F,g,?_,m,fun y h => w (y-x) (j y h)⟩
  change E ↑(x-x) = _
  rwa [sub_self]

end
end Tame.Turnover

end
