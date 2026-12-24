module

public import ConeArray

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

def cell (m n k : ℕ) := Nat.pair m (Nat.pair n k)

def tripleLevels (H : ℝ) := arrayLevels H

@[simp] theorem tripleLevels_first (H : ℝ) (m n k : ℕ) :
    tripleLevels H (cell m n k) false = rate H (Nat.pair n k) :=
  arrayLevels_first _ _ _

@[simp] theorem tripleLevels_second (H : ℝ) (m n k : ℕ) :
    tripleLevels H (cell m n k) true = rate H m :=
  arrayLevels_second _ _ _

theorem pair_rate_tendsto (H : ℝ) (n : ℕ) :
    Tendsto (fun k => rate H (Nat.pair n k)) atTop (𝓝 0) :=
  (rate_tendsto H).comp (tendsto_atTop_mono (Nat.right_le_pair n) tendsto_id)

end
end Tame.Ray.Box

end
