module

public import Intrexagon.LayerExtend
public import Intrexagon.CellMatch
public import RoundTriangle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v t l ε : ℝ} {e f : Plane → R3} {g k : R3 → Sphere} {h : Sphere → Sphere}
  {x y : R3} {z : Plane}

def ax (s : ℝ) : R3 := (s,0)
abbrev axis := ax '' spanI

theorem ax_mem (i : t ∈ spanI) : ax t ∈ box :=
  box_iff.mpr ⟨i,inner_slab zero_inner⟩

theorem ax_pole (i : |t| = 1) : ax t ∈ cube := by simp [ax,Prod.norm_mk,i]

theorem axis_sub : axis ⊆ box := image_subset_iff.mpr fun _ i => ax_mem i

theorem minus : ax (-1) ∈ cube := ax_pole (by norm_num)
theorem plus : ax 1 ∈ cube := ax_pole abs_one

theorem box_compact : IsCompact box := isCompact_closedBall _ _

namespace Cone
open NormedSpace
variable {f g : R3 → R3}

theorem unit (i : x ∈ cube) : dir x = x := normalize_eq_self_of_norm_eq_one (cube_iff.mp i)
theorem edge (f : R3 → R3) : EqOn (extend f) f cube := by
  intro x i
  rw [extend,unit i,cube_iff.mp i,one_smul]

theorem whole (p : Fit f cube cube) : Fit (extend f) box box := by
  let g := invFunOn f cube
  have k := p.inverse cube_compact
  have a : LeftInverse (extend g) (extend f) := extend_left p.maps (fun _ m => p.left m)
  have b : LeftInverse (extend f) (extend g) := extend_left k.maps (fun _ m => p.right m)
  have m {u : R3 → R3} (q : Fit u cube cube) : MapsTo (extend u) box box := by
    intro x i
    simpa [box,extend_norm q.maps x] using (show ‖x‖ ≤ 1 by simpa using i)
  exact ⟨(extend_cont p.cont (fun x => (extend_norm p.maps x).le)).continuousOn,
    m p,a.injective.injOn,fun x i => ⟨_,m k i,b x⟩⟩

theorem axial (u : f (ax (-1)) = ax (-1)) (v : f (ax 1) = ax 1) (t) :
    extend f (ax t) = ax t := by
  by_cases e : ax t = 0
  · rw [e,extend_zero]
  have n : (dir (ax t)).2 = 0 := by simp [dir,NormedSpace.normalize,ax]
  have h := cube_iff.mp (dir_mem e)
  rw [Prod.norm_def,n,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs] at h
  have l : f (dir (ax t)) = dir (ax t) := by
    rcases (abs_eq one_pos.le).mp h with a|a
    · rwa [show dir (ax t) = ax 1 from Prod.ext a n]
    rwa [show dir (ax t) = ax (-1) from Prod.ext a n]
  rw [extend,l]
  exact norm_smul_normalize _

end Cone
end
end Tame.Matching

end
