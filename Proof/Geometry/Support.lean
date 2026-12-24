module

public import Tame.Stability
public import Piercing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
namespace Tame
open Set Filter Topology Direct
theorem Direct.Knotted.stable {v : V6} (h : Direct.Knotted v) :
    ∀ᶠ w in 𝓝 v, Direct.Knotted w := by
  filter_upwards [embedded_hexagon_stable v h.1] with w hw
  obtain ⟨H,_,_,_,e⟩ := hw.2
  refine ⟨hw.1, ?_⟩
  rintro ⟨G,g⟩
  exact h.2 ⟨(H 1).trans G,(image_comp G (H 1) _).trans ((congrArg _ e).trans g)⟩

namespace Direct
abbrev Form := Space →ₗ[ℝ] ℝ
lemma edgeH (H : Form) (s : ℝ) (A B : Space) (t : ℝ) :
    H (edge A B t)-s = (1-t)*(H A-s)+t*(H B-s) := by
  simp only [edge,map_add,map_smul,smul_eq_mul]; ring
lemma triH (H : Form) (s : ℝ) (A B C : Space) {a b c : ℝ} (e : a+b+c=1) :
    H (a • A + b • B + c • C)-s = a*(H A-s)+b*(H B-s)+c*(H C-s) := by
  simp only [map_add,map_smul,smul_eq_mul]; linear_combination s*e

lemma flat {A B C p : Space} {H : Form} {s : ℝ}
    (a : H A-s=0) (b : H B-s=0) (c : H C-s=0) (t : p ∈ T A B C) : H p-s=0 := by
  obtain ⟨_,_,_,_,_,_,n,rfl⟩ := t
  rw [triH H s _ _ _ n,a,b,c]; ring
lemma forbid {A B C D E : Space} {H : Form} {s : ℝ}
    (a : H A-s≤0) (b : H B-s≤0) (c : H C-s≤0) (d : 0<H D-s) (e : 0<H E-s) :
    ¬ Hit A B C D E := by
  rintro ⟨_,⟨t,⟨l,r⟩,rfl⟩,x,y,z,hx,hy,hz,n,p⟩
  have f := edgeH H s D E t
  rw [p,triH H s _ _ _ n] at f
  rcases le_total (H D-s) (H E-s) with h|h <;> nlinarith [sub_nonneg.mpr r]
lemma distinctEdges {v : V6} (tr : Knotted v) (i j : Fin 6)
    (e : i ≠ j) (ji : j+1 ≠ i) (ij : i+1 ≠ j) (s t : Time) :
    edge (v i) (v (i+1)) s ≠ edge (v j) (v (j+1)) t := by
  exact fun h => disjoint_left.mp (tr.edges i j ⟨e,ji,ij⟩) ⟨s,s.property,h⟩ ⟨t,t.property,rfl⟩
end Direct
end Tame

end
