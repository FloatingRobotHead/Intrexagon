module

public import Intrexagon.Independent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

def distant (G : Strip → Strip) (δ : ℝ) := {p : Strip × Strip | δ ≤ dist (G p.2) (G p.1)}

def spaceFor (G : Strip → Strip) (δ : ℝ) (x : Strip) := buffer (distant G δ) (x,x)

variable {G : Strip → Strip} {δ : ℝ} {x y : Strip}

theorem spaceFor_pos (c : Continuous G) (h : 0 < δ) (x : Strip) : 0 < spaceFor G δ x := by
  have d : IsClosed (distant G δ) :=
    isClosed_le continuous_const ((c.comp continuous_snd).dist (c.comp continuous_fst))
  apply buffer_pos
  rw [d.closure_eq]
  simpa [distant] using h

theorem spaceFor_dist (a : dist y x < spaceFor G δ x) : dist (G y) (G x) < δ := by
  by_contra! bad
  have m : (x,y) ∈ distant G δ := bad
  have e := buffer_mem m (x,x)
  rw [dist_prod_same_left,dist_comm] at e
  exact a.not_ge e

def amplitude (G : Strip → Strip) (δ : ℝ) (A : Set Strip) (E : Set Event) (x : Strip) :=
  min (spaceFor G δ x) (min (buffer A x) (buffer E (x,0)))

variable {A B : Set Strip} {E F : Set Event}

theorem amplitude_nn (G δ A E x) : 0 ≤ amplitude G δ A E x :=
  le_min (buffer_nn _ _) (le_min (buffer_nn _ _) (buffer_nn _ _))

theorem amplitude_le (G δ A E x) : amplitude G δ A E x ≤ spaceFor G δ x :=
  min_le_left _ _

theorem amplitude_zero (h : x ∈ A) (G δ E) : amplitude G δ A E x = 0 :=
  le_antisymm ((min_le_right _ _).trans ((min_le_left _ _).trans_eq (buffer_eq h)))
    (amplitude_nn _ _ _ _ _)

theorem amplitude_pos (c : Continuous G) (h : 0 < δ)
    (m : x ∉ closure A) (free : (x,0) ∉ closure E) : 0 < amplitude G δ A E x :=
  lt_min (spaceFor_pos c h _) (lt_min (buffer_pos m) (buffer_pos free))

theorem amplitude_bound {a : ℝ} (m : (x,a) ∈ E) (h : 0 ≤ a) (G δ A) : amplitude G δ A E x ≤ a := by
  have e := buffer_mem m (x,0)
  rw [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg h] at e
  exact (min_le_right _ _).trans ((min_le_right _ _).trans e)

theorem amplitude_lip (G δ A E x y) :
    |amplitude G δ A E x - amplitude G δ A E y| ≤ dist x y := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (buffer_lip _ _ _) ?_))
  · simpa only [spaceFor,Prod.dist_eq (x := (x,x)),max_self] using buffer_lip (distant G δ) (x,x) (y,y)
  simpa only [dist_prod_same_right] using buffer_lip E (x,0) (y,0)

def stepY (G : Strip → Strip) (δ : ℝ) (A B : Set Strip) (E F : Set Event) (x : Strip) :=
  (amplitude G δ A E x - amplitude G δ B F x) / 4

theorem stepY_lip (G δ A B E F x y) :
    2 * dist (stepY G δ A B E F x) (stepY G δ A B E F y) ≤ dist x y := by
  rw [Real.dist_eq,stepY,stepY,← sub_div,sub_sub_sub_comm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
    ← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  have e := (abs_sub _ _).trans (add_le_add (amplitude_lip G δ A E x y) (amplitude_lip G δ B F x y))
  rw [← two_mul] at e
  exact (mul_le_mul_of_nonneg_left e zero_le_two).trans_eq (by rw [← mul_assoc,mul_comm _ (dist _ _)]; norm_num)

theorem stepY_size (c : Continuous G) (h : 0 < δ) (A B E F x) :
    |stepY G δ A B E F x| < spaceFor G δ x := by
  rw [stepY,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ 4))
    (div_lt_self (spaceFor_pos c h x) (by norm_num))
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (amplitude_nn _ _ _ _ _)).trans (amplitude_le _ _ _ _ _),
     (sub_le_self _ (amplitude_nn _ _ _ _ _)).trans (amplitude_le _ _ _ _ _)⟩

theorem stepY_zero (a : x ∈ A) (b : x ∈ B) (G δ E F) : stepY G δ A B E F x = 0 := by
  rw [stepY,amplitude_zero a,amplitude_zero b,sub_self,zero_div]

theorem stepY_rise (c : Continuous G) (h : 0 < δ)
    (m : x ∉ closure A) (b : x ∈ B) (free : (x,0) ∉ closure E) (F) :
    0 < stepY G δ A B E F x := by
  rw [stepY,amplitude_zero b,sub_zero]
  exact div_pos (amplitude_pos c h m free) (by norm_num)

theorem stepY_fall (c : Continuous G) (h : 0 < δ)
    (a : x ∈ A) (m : x ∉ closure B) (free : (x,0) ∉ closure F) (E) :
    stepY G δ A B E F x < 0 := by
  rw [stepY,amplitude_zero a]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (amplitude_pos c h m free)) (by norm_num)

theorem scaled_gap {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (lt : x.2.2 < y.2.2) (u : x ∈ A ∨ (x,y.2.2-x.2.2) ∈ E)
    (v : y ∈ B ∨ (y,y.2.2-x.2.2) ∈ F) (G δ) :
    x.2.2 + a * stepY G δ A B E F x < y.2.2 + a * stepY G δ A B E F y := by
  let d := y.2.2 - x.2.2
  have p : 0 < d := sub_pos.mpr lt
  have side {z C D} (h : z ∈ C ∨ (z,d) ∈ D) {b : ℝ} (hb : 0 ≤ b) :
      amplitude G δ C D z - b ≤ d := by
    apply (sub_le_self _ hb).trans
    exact h.elim (fun m => (amplitude_zero m _ _ _).trans_le p.le)
      (fun m => amplitude_bound m p.le _ _ _)
  rw [← sub_lt_iff_lt_add,add_sub_assoc,← lt_sub_iff_add_lt',← mul_sub,stepY,stepY,← sub_div,
    sub_eq_add_neg _ (_ - _),neg_sub]
  have s := add_le_add (side u (amplitude_nn G δ B F x)) (side v (amplitude_nn G δ A E y))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s (by norm_num : (0:ℝ) ≤ 4))
    ha.1.le).trans_lt ?_
  apply (mul_le_of_le_one_left (div_nonneg (add_nonneg p.le p.le) (by norm_num : (0:ℝ) ≤ 4)) ha.2).trans_lt
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 4),← two_mul,mul_comm d]
  exact mul_lt_mul_of_pos_right (by norm_num) p

end
end Tame.Flow

end
