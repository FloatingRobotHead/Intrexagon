module

public import Intrexagon.Consequences.Tame.Cyclic
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-!
# Reading a hexagon in either cyclic orientation

Reversal sends an interior edge point to parameter 1 − s on the reversed
edge. A vertex remains at parameter zero, now on the other adjacent edge.
-/

namespace IndependentIntrexagon
noncomputable section

private def reverseParam (p : Fin 6 × EdgeTime) : Fin 6 × EdgeTime :=
  if h : p.2.val = 0 then (-p.1,p.2)
  else (-(p.1 + 1),⟨1 - p.2.val, sub_nonneg.mpr p.2.property.2.le,
    sub_lt_self _ (lt_of_le_of_ne p.2.property.1 (Ne.symm h))⟩)

private theorem reverseParam_involutive : Function.Involutive reverseParam := by
  rintro ⟨i,t⟩
  by_cases zero : t.val = 0
  · simp [reverseParam,zero]
  · have nz : 1 - t.val ≠ 0 := (sub_pos.mpr t.property.2).ne'
    simp [reverseParam,zero,nz]

private theorem reverseParam_edge (v : Fin 6 → Space) (p : Fin 6 × EdgeTime) :
    polygonMap v (reverseParam p) = polygonMap (fun i => v (-i)) p := by
  rcases p with ⟨i,t⟩
  by_cases zero : t.val = 0
  · simp [reverseParam,zero,polygonMap,edge]
  · simp [reverseParam,zero,polygonMap,edge,add_comm]

theorem TrefoilHexagon.reverse {v : Fin 6 → Space} (h : TrefoilHexagon v) :
    TrefoilHexagon (fun i => v (-i)) := by
  obtain ⟨inj,m,iso⟩ := h
  refine ⟨?_,m,by rwa [polygon_range_reverse]⟩
  intro p q e
  apply reverseParam_involutive.injective
  apply inj
  rwa [reverseParam_edge,reverseParam_edge]

theorem TrefoilHexagon.rotate {p : Fin 6 → Space} (h : TrefoilHexagon p) (k : Fin 6) :
    TrefoilHexagon (fun i => p (i+k)) := by
  obtain ⟨inj,m,iso⟩ := h
  refine ⟨?_,m,by rwa [polygon_range_rotate]⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have e : (i+k,x) = (j+k,y) := by
    apply inj
    simpa only [polygonMap, add_right_comm i 1 k, add_right_comm j 1 k] using eq
  obtain ⟨left,right⟩ := Prod.mk.inj e
  exact Prod.ext (add_right_cancel left) right

end
end IndependentIntrexagon

end
