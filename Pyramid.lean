module
public import PLFace
public import FlatTools

@[expose] public section
namespace WeakSakuma
open Set Topology Function Terminal HalfSquare
noncomputable section

def pyramid : Set R3 := {p | ‖p.2‖ ≤ p.1 ∧ p.1 ≤ 1}

abbrev Peak := ↥pyramid

def conePoint (b : Box) (t : I) : Peak :=
  ⟨(t.val,t.val • b.val),by
    refine ⟨?_,t.property.2⟩
    change ‖t.val • b.val‖ ≤ t.val
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_right t.property.1 (show ‖b.val‖ ≤ 1 by simpa only [Metric.mem_closedBall,dist_zero_right] using b.property)⟩

abbrev Finite3 (f : Peak → R3) : Prop := Tame.Poly.Writes univ Subtype.val f

end
end WeakSakuma
end
