module

public import Intrexagon.Descent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {X : Type*} [MetricSpace X] {S T : Set X} {x y : X}

open Classical in
def buffer (S : Set X) (x : X) : ℝ := if S.Nonempty then min 1 (infDist x S) else 1

theorem buffer_nn (S : Set X) (x : X) : 0 ≤ buffer S x := by
  unfold buffer
  split
  · exact le_min zero_le_one infDist_nonneg
  exact zero_le_one

theorem buffer_le (S : Set X) (x : X) : buffer S x ≤ 1 := by
  unfold buffer
  split
  · exact min_le_left _ _
  exact le_rfl

theorem buffer_mem (h : y ∈ S) (x : X) : buffer S x ≤ dist x y := by
  rw [buffer,ite_eq_left (show S.Nonempty from ⟨y,h⟩)]
  exact (min_le_right _ _).trans (infDist_le_dist_of_mem h)

theorem buffer_eq (h : x ∈ S) : buffer S x = 0 :=
  le_antisymm ((buffer_mem h _).trans_eq (dist_self _)) (buffer_nn _ _)

theorem buffer_pos (h : x ∉ closure S) : 0 < buffer S x := by
  unfold buffer
  split
  · rename_i s
    exact lt_min zero_lt_one ((infDist_pos_iff_notMem_closure s).mp h)
  exact zero_lt_one

theorem buffer_anti (a : S ⊆ T) (x : X) : buffer T x ≤ buffer S x := by
  by_cases h : S.Nonempty
  · rw [buffer,ite_eq_left (h.mono a),buffer,ite_eq_left h]
    exact min_le_min le_rfl (infDist_le_infDist_of_subset a h)
  simp only [buffer,h,↓reduceIte]
  change buffer T x ≤ 1
  exact buffer_le T x

theorem buffer_lip (S : Set X) (x y : X) : |buffer S x - buffer S y| ≤ dist x y := by
  unfold buffer
  split
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (lipschitz_infDist_pt S).dist_le_mul x y
  simp

theorem buffer_cont (S : Set X) : Continuous (buffer S) := by
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using buffer_lip S x y

variable {ι : Type*} (D : ι → Set X)

def pocket (i : ι) : Set X :=
  {x | buffer (D i) x < buffer ((⋃ j, D j) \ D i) x}

theorem pocket_open (i : ι) : IsOpen (pocket D i) :=
  isOpen_lt (buffer_cont _) (buffer_cont _)

theorem pocket_mem {i : ι} (h : x ∈ D i) (sep : x ∉ closure ((⋃ j, D j) \ D i)) :
    x ∈ pocket D i := by
  change buffer _ _ < _
  rw [buffer_eq h]
  exact buffer_pos sep

theorem pocket_unique (disj : Pairwise (Disjoint on D)) {i j : ι}
    (hi : x ∈ pocket D i) (hj : x ∈ pocket D j) : i = j := by
  by_contra ne
  have a : D j ⊆ (⋃ k, D k) \ D i :=
    fun _ e => ⟨mem_iUnion.mpr ⟨j,e⟩,fun b => disjoint_left.mp (disj ne) b e⟩
  have b : D i ⊆ (⋃ k, D k) \ D j :=
    fun _ e => ⟨mem_iUnion.mpr ⟨i,e⟩,fun d => disjoint_left.mp (disj ne) e d⟩
  exact (lt_of_lt_of_le hi (buffer_anti a x)).not_ge (le_of_lt (lt_of_lt_of_le hj (buffer_anti b x)))

end
end Tame.Flow

end
