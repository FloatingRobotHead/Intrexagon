module

public import Intrexagon.ApartGuard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def score (A H : ℝ → ℝ) (δ i j : ℝ) := H i * (A j + δ) - H j * (A i + δ)

def Gap (A H : ℝ → ℝ) (S : Set ℝ) (δ : ℝ) :=
  ∀ i ∈ S, 0 < H i → ∀ j ∈ S, H j < 0 → score A H δ i j < 0 ∨ score (-A) H δ i j < 0

def Below (A H : ℝ → ℝ) (S : Set ℝ) (δ : ℝ) :=
  ∀ i ∈ S, 0 < H i → ∀ j ∈ S, H j < 0 → score A H δ i j < 0

variable {A H : ℝ → ℝ} {S : Set ℝ} {i j k u δ : ℝ}

theorem turn (A H : ℝ → ℝ) (δ i j : ℝ) :
    score A (-H) δ j i = score A H δ i j := by simp only [score,Pi.neg_apply]; ring

theorem Gap.turn_over (g : Gap A H S δ) : Gap A (-H) S δ := by
  intro i a h j b w
  rw [turn,turn]
  exact g _ b (by simpa using w) _ a (by simpa using h)

theorem Gap.flip (g : Gap A H S δ) : Gap (-A) H S δ := by
  intro i a h j b w
  rw [neg_neg]
  exact (g i a h j b w).symm

theorem strict (d : 0 < δ) (p : 0 < H i) (n : H j < 0) (x : score A H δ i j ≤ 0) :
    0 < score (-A) H δ i j := by
  have e : score A H δ i j + score (-A) H δ i j = 2 * δ * (H i-H j) := by
    simp only [score,Pi.neg_apply]; ring
  linarith only [x,e,mul_pos (mul_pos two_pos d) (sub_pos.mpr (n.trans p))]

theorem Gap.strict_left (g : Gap A H S δ) (d : 0 < δ) (a : i ∈ S)
    (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (x : score A H δ i j ≤ 0) : score A H δ i j < 0 :=
  (g i a p j b n).resolve_right (strict d p n x).not_gt

theorem opposing_at_zero (d : 0 < δ) (z : H i = 0) (j0 : H j < 0) (k0 : H k < 0)
    (q : score A H δ i j ≤ 0) (r : score (-A) H δ i k ≤ 0) : False := by
  simp only [score,z,zero_mul,zero_sub,neg_nonpos,Pi.neg_apply] at q r
  have v := nonpos_of_mul_nonneg_right q j0
  have w := nonpos_of_mul_nonneg_right r k0
  linarith only [v,w,d]

theorem continuous_score (ca : ContinuousOn A S) (ch : ContinuousOn H S) (δ j : ℝ) :
    ContinuousOn (fun i => score A H δ i j) S :=
  (ch.mul continuousOn_const).sub (continuousOn_const.mul (ca.add continuousOn_const))

theorem Gap.row (g : Gap A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (c : k ∈ S) (m : H k < 0) (x : score A H δ i j < 0) : score A H δ i k < 0 := by
  by_contra f
  have y := (g i a p k c m).resolve_left f
  let R := fun t => min (H t) (min (-score A H δ t j) (-score (-A) H δ t k))
  have cr : ContinuousOn R S :=
    ch.inf ((continuous_score ca ch δ j).neg.inf (continuous_score ca.neg ch δ k).neg)
  have hi : 0 < R i := lt_min p (lt_min (neg_pos.mpr x) (neg_pos.mpr y))
  have hj : R j < 0 := lt_of_le_of_lt (min_le_left _ _) n
  obtain ⟨t,mt,z⟩ := conn.intermediate_value b a cr (show (0:ℝ) ∈ Icc (R j) (R i) from
    ⟨hj.le,hi.le⟩)
  have w : 0 ≤ R t := z.ge
  simp only [R,le_min_iff,neg_nonneg] at w
  rcases w.1.eq_or_lt with h|h
  · exact opposing_at_zero d h.symm n m w.2.1 w.2.2
  have s := g.strict_left d mt h b n w.2.1
  have u := g.flip.strict_left d mt h c m w.2.2
  exact (show 0 < R t from lt_min h (lt_min (neg_pos.mpr s) (neg_pos.mpr u))).ne' z

theorem Gap.extend (g : Gap A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (x : score A H δ i j < 0) : Below A H S δ := by
  intro u mu pu v mv nv
  rw [← turn]
  apply g.turn_over.row d conn ca ch.neg mv (by simpa using nv) a (by simpa using p)
    mu (by simpa using pu)
  rw [turn]
  exact g.row d conn ca ch a p b n mv nv x

theorem Gap.common (g : Gap A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0) :
    Below A H S δ ∨ Below (-A) H S δ :=
  (g i a p j b n).imp (g.extend d conn ca ch a p b n) (g.flip.extend d conn ca.neg ch a p b n)

end
end Tame.Section

end
