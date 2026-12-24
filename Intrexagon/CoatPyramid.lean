module

public import Intrexagon.CoatJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}

theorem dir_le {u v : ℝ} (h : u ≤ v) : dir u ≤ dir v := by
  rcases lt_or_ge v 0 with m|m
  · rw [dir_neg m,dir_neg (h.trans_lt m)]
  rcases lt_or_ge 0 u with p|p
  · rw [dir_pos p,dir_pos (p.trans_le h)]
  exact (dir_nonpos.mpr p).trans (dir_nonneg.mpr m)

structure Push (a : P) (r : ℝ) (F : (ℝ × P) ≃ₜ (ℝ × P)) : Prop where
  second : ∀ u, (F u).2 = u.2
  mono : ∀ u v, u.2 = v.2 → u.1 < v.1 → (F u).1 < (F v).1
  up : ∀ u, u.1 ≤ (F u).1
  active : ∀ u, u.1 < (F u).1 ↔ u ∈ ball (0,a) r

def tent (a : P) (r : ℝ) (x : ℝ × P) := Flow.halfMargin r (dist x (0,a))

omit [NormedSpace ℝ P] in
theorem tent_cont (a : P) (r : ℝ) : Continuous (tent a r) := by unfold tent Flow.halfMargin; fun_prop

omit [NormedSpace ℝ P] in
theorem tent_rise (a : P) (r : ℝ) (x y : ℝ × P)
    (e : x.2 = y.2) (h : x.1 < y.1) :
    x.1 + tent a r x < y.1 + tent a r y := by
  exact Flow.add_step ((le_abs_self _).trans_lt (Flow.halfMargin_lip r e h (abs_dist_sub_le x y (0,a))))

theorem tent_push [ProperSpace P] (p : 0 < r) (a : P) :
    ∃ F, Push a r F ∧ ∀ z, F z = (z.1+tent a r z,z.2) := by
  have b (x : ℝ × P) : |tent a r x| ≤ r := by
    rw [abs_of_nonneg (show 0 ≤ tent a r x from le_max_left ..)]
    exact Flow.halfMargin_le p.le dist_nonneg
  obtain ⟨F,_,k⟩ := Flow.rising_product (tent_cont a r) b (tent_rise a r)
  refine ⟨F,⟨fun u => by rw [k],?_,?_,?_⟩,k⟩
  · intro x y e h
    rw [k,k]
    exact tent_rise a r x y e h
  · intro x
    rw [k]
    exact le_add_of_nonneg_right (le_max_left _ _)
  intro x
  rw [k,lt_add_iff_pos_right,tent,Flow.halfMargin_pos,mem_ball]

namespace Push
variable (p : Push a r F)
include p

omit [NormedSpace ℝ P] in
theorem fixed (n : u ∉ ball (0,a) r) : F u = u :=
  Prod.ext (le_antisymm (not_lt.mp (mt (p.active _).mp n)) (p.up _)) (p.second _)

omit [NormedSpace ℝ P] in
theorem stays : F u ∈ ball (0,a) r ↔ u ∈ ball (0,a) r := by
  constructor
  · exact fun e => by_contra fun t => t ((p.fixed t) ▸ e)
  intro t
  by_contra e
  exact e ((F.injective (p.fixed e)).symm ▸ t)

omit [NormedSpace ℝ P] in
theorem ordered {v : ℝ × P} (e : u.2 = v.2) (l : u.1 ≤ v.1) :
    (F u).1 ≤ (F v).1 := by
  rcases l.eq_or_lt with t|t
  · rw [Prod.ext t e]
  exact (p.mono _ _ e t).le

end Push
end
end Tame.Coat

end
