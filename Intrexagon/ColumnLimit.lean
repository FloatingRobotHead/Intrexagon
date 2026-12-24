module

public import Intrexagon.MadeStrip
public import Intrexagon.ConvergingMoves
public import Intrexagon.LocalCylinder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Filter Topology Metric Turn
noncomputable section
variable {M : Strip ≃ₜ Strip} {u v : Z} {r s : ℝ} {f g : ℝ → Strip} {I : Set ℝ}

def wall (u : Z) (r : ℝ) : Set Strip := Prod.snd ⁻¹' (ball u r)ᶜ

theorem wall_closed (u : Z) (r : ℝ) : IsClosed (wall u r) :=
  isOpen_ball.isClosed_compl.preimage continuous_snd

theorem wall_invariant (h : EqOn M id (wall u r)) (x : Strip) :
    (M x).2 ∈ ball u r ↔ x.2 ∈ ball u r := by
  constructor
  · intro a
    by_contra k
    rw [show M x = x from h k] at a
    exact k a
  intro b
  by_contra j
  have w : M x = x := M.injective (h (show M x ∈ wall u r from j))
  exact j (by rwa [w])

theorem wall_small (h : EqOn M id (wall u r)) (m : ∀ x, (M x).1 = x.1)
    (p : 0 < r) : Small M (r+r) := by
  intro x
  by_cases k : x.2 ∈ ball u r
  · rw [Prod.dist_eq,m,dist_self,max_lt_iff]
    have a := mem_ball.mp ((wall_invariant h x).mpr k)
    have b := mem_ball.mp k
    exact ⟨add_pos p p,(dist_triangle_right _ _ _).trans_lt (add_lt_add a b)⟩
  rw [show M x = x from h k,dist_self]
  exact add_pos p p

variable {A : ℕ → Strip ≃ₜ Strip}

theorem fixed_limit (l : Tendsto (fun n => PL.pair (A n)) atTop (𝓝 (PL.pair M)))
    {x : Strip} {n : ℕ} (h : ∀ j ≥ n, A j x = A n x → A (j+1) x = A j x) :
    M x = A n x := by
  apply tendsto_nhds_unique (PL.eval_limit l x)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with j m
  induction j,m using Nat.le_induction with
  | base => rfl
  | succ j m ih => exact ih.trans (h j m ih.symm).symm

end
end Tame.Stack

namespace Tame.Level
open Set Filter Topology Metric Turn Stack
noncomputable section
variable {M N : Strip ≃ₜ Strip} {u : Z} {δ ε : ℝ}
def OutsideAgree (M N : Strip ≃ₜ Strip) (u : Z) (ε : ℝ) :=
  EqOn M N (M ⁻¹' wall u ε)

theorem OutsideAgree.symm (a : OutsideAgree M N u ε) : OutsideAgree N M u ε := by
  intro x w
  have p : M (M.symm (N x)) ∈ wall u ε := by rw [M.apply_symm_apply]; exact w
  have e := N.injective ((a p).symm.trans (M.apply_symm_apply _))
  exact (M.apply_symm_apply (N x)).symm.trans (congrArg M e)

theorem OutsideAgree.mono (a : OutsideAgree M N u ε) (e : ε ≤ δ) : OutsideAgree M N u δ :=
  fun _ v => a (fun l => v (ball_subset_ball e l))

theorem OutsideAgree.local (a : OutsideAgree M N u ε) (x : Strip)
    (v : ε < dist (M x).2 u) : M =ᶠ[𝓝 x] N := by
  filter_upwards [(M.continuous.snd.dist (continuous_const (y := u))).continuousAt.eventually
    (lt_mem_nhds v)] with y h using a (not_lt.mpr h.le)

theorem OutsideAgree.settles {A : ℕ → Strip ≃ₜ Strip} {d : ℕ → ℝ}
    (h : ∀ n, OutsideAgree M (A n) u (d n)) (t : Tendsto d atTop (𝓝 0)) :
    PL.Settles A M := by
  intro D o b
  obtain ⟨_,⟨x,q,rfl⟩,e⟩ := off_column (M.isOpenMap _ o) (b.image M) u
  obtain ⟨ε,p,m⟩ := exists_between (dist_pos.mpr e)
  have w : IsOpen {y | ε < dist (M y).2 u} :=
    isOpen_lt continuous_const (M.continuous.snd.dist continuous_const)
  refine ⟨_,inter_subset_left,o.inter w,⟨x,q,m⟩,?_⟩
  filter_upwards [t.eventually (gt_mem_nhds p)] with n l y z
  exact (h n (not_lt.mpr (l.le.trans (le_of_lt z.2)))).symm

end
end Tame.Level

end
