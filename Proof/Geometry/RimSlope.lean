module
public import MarkedExterior

@[expose] public section
namespace WeakSakuma
open Set Radial Tame.Poly

theorem rim_slope {F : Domain → R3} (pl : Tame.Subdivision.WrapPL F) (m : ℤ) :
    ∃ g : Plane → R3, Form (range rim) g ∧ ∀ s, g (rim s) = slope F m s := by
  have t := squareRead_form (range rim)
  refine ⟨fun z => slope F m (modOne (squareRead z)),?_,?_⟩
  · simpa only [Tame.Subdivision.angles,modOne_zmul,slope]
      using pl.angle t (t.mul (m:ℝ)) (isCompact_range rim_cont)
  intro s
  exact congrArg (slope F m) (rim_inj (squareRead_rim (rim_norm _)))

end WeakSakuma
end
