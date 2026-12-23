module

public import Intrexagon.Consequences.Further
public import Intrexagon.MainTheorem

@[expose] public section

namespace IndependentIntrexagon
/-- Supply only the public Intrexagon theorem to the independent corollaries. -/
theorem all_knots : IntrexagonTheorem := by
  intro K kn
  exact Tame.universal_intrexagon ⟨K.curve, K.periodic, K.continuous, K.embedded⟩ kn
end IndependentIntrexagon

end
