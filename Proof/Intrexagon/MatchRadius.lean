module

public import Intrexagon.MatchSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b v t r : ℝ} {d e : Plane → R3} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open NormedSpace
variable {ρ : R3 → ℝ} {C : Set R3} {s : ℝ}

structure Radius (ρ : R3 → ℝ) (C : Set R3) (r : ℝ) : Prop where
  cont : Continuous ρ
  pos : ∀ x, 0 < ρ x
  le : ∀ x, ρ x ≤ 1
  fixed : ∀ x, ρ x = 1 ↔ x ∈ C
  width : ∀ x, ρ x * ‖x.2‖ ≤ r
  neg : ax (-1) ∈ C
  plus : ax 1 ∈ C

theorem radius (p : 0 < r) (c : IsClosed C) (a : ax (-1) ∈ C) (b : ax 1 ∈ C)
    (n : ∀ x ∈ C, ‖x.2‖ ≤ r) : ∃ ρ, Radius ρ C r := by
  let d (x : R3) := max r ‖x.2‖ + infDist x C
  have q : Continuous d :=
    (continuous_const.max continuous_snd.norm).add (continuous_infDist_pt C)
  have i (x) : max r ‖x.2‖ ≤ d x := le_add_of_nonneg_right infDist_nonneg
  have j (x) : r ≤ d x := (le_max_left _ _).trans (i x)
  have z (x) := p.trans_le (j x)
  refine ⟨fun x => r / d x,continuous_const.div q (fun x => (z x).ne'),
    fun x => div_pos p (z x),fun x => (div_le_one (z x)).mpr (j x),?_,?_,a,b⟩
  · intro x
    rw [div_eq_one_iff_eq (z x).ne']
    constructor
    · intro h
      rw [c.mem_iff_infDist_zero ⟨_,a⟩]
      unfold d at h
      exact le_antisymm (by linarith [le_max_left r ‖x.2‖]) infDist_nonneg
    intro h
    simp [d,infDist_zero_of_mem h,max_eq_left (n _ h)]
  intro x
  exact (mul_le_mul_of_nonneg_left ((le_max_right r _).trans (i x))
    (div_pos p (z x)).le).trans_eq (div_mul_cancel₀ _ (z x).ne')

def shrink (ρ : R3 → ℝ) (x : R3) : R3 := ρ (dir x) • x

theorem ray (i : x ∈ cube) (p : 0 ≤ t) : ‖t • x‖ = t := by
  rw [norm_smul_of_nonneg p,cube_iff.mp i,mul_one]

theorem ray_in (i : x ∈ cube) (p : t ∈ times) : t • x ∈ box := by
  rw [box,mem_closedBall,dist_zero_right,ray i p.1]
  exact p.2

theorem read_ray (i : x ∈ cube) (p : 0 < t) : dir (t • x) = x :=
  (normalize_smul_of_pos p x).trans (Cone.unit i)

theorem ray_eq (i : x ∈ cube) (j : y ∈ cube) (p : 0 < t) (q : 0 < s)
    (e : t • x = s • y) : x = y ∧ t = s :=
  ⟨(read_ray i p).symm.trans ((congrArg dir e).trans (read_ray j q)),
    (ray i p.le).symm.trans ((congrArg norm e).trans (ray j q.le))⟩

theorem coordinates (m : x ∈ box) : ∃ v ∈ cube, ∃ t ∈ times, t • v = x := by
  by_cases e : x = 0
  · exact ⟨_,plus,0,start_time,by rw [zero_smul,e]⟩
  exact ⟨_,dir_mem e,‖x‖,⟨norm_nonneg _,by simpa using m⟩,norm_smul_normalize _⟩

end
end Tame.Matching

end
