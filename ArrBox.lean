module
public import Arrangement
public import ExteriorCells
public import CommonCells

@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Metric
noncomputable section

namespace BoxPlanes

def xFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₁,r⟩
def yFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₂,r⟩
def zFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₃,r⟩

def faces (r : ℝ) : Set (AffineTest R3) :=
  {xFace r,xFace (-r),yFace r,yFace (-r),zFace r,zFace (-r)}

theorem finite (r : ℝ) : (faces r).Finite := by simp [faces]

theorem transfer {x y : R3} {r : ℝ}
    (pos : ∀ p ∈ faces r, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ faces r, p.eval x ≤ 0 → p.eval y ≤ 0) :
    x ∈ closedBall (0:R3) r → y ∈ closedBall (0:R3) r := by
  have bounds {a b : ℝ} (lo : 0 ≤ a-(-r) → 0 ≤ b-(-r))
      (hi : a-r ≤ 0 → b-r ≤ 0) : |a| ≤ r → |b| ≤ r := by
    simp only [abs_le,sub_nonneg,sub_nonpos] at *
    exact fun h => ⟨lo h.1,hi h.2⟩
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  intro h
  exact ⟨bounds (pos (xFace (-r)) (by simp [faces])) (neg (xFace r) (by simp [faces])) h.1,
    bounds (pos (yFace (-r)) (by simp [faces])) (neg (yFace r) (by simp [faces])) h.2.1,
    bounds (pos (zFace (-r)) (by simp [faces])) (neg (zFace r) (by simp [faces])) h.2.2⟩

end BoxPlanes
open BoxPlanes

variable {F : Domain → R3}

theorem exterior_arrangement_from_boundary (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (wall : ∃ S : Set PlaneTest, S.Finite ∧
      ∀ x ∈ F '' Tube, x ∉ F '' OpenTube → ∃ p ∈ S, p.eval x = 0) (R : ℝ)
    {M : Set R3} {k : ℕ} (poly : FiniteHulls M k) :
    ∃ (J : Type) (_ : Fintype J) (A : FiniteCells R3 J), A.region = exterior F R ∧
      ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M := by
  obtain ⟨S,hs,cover⟩ := wall
  let := hs.fintype
  let := (finite R).fintype
  let A : FiniteCells R3 (↥S ⊕ ↥(faces R)) := {
    test := Sum.elim (fun s => s.val.toAffineTest) Subtype.val
    region := exterior F R
    compact := (isCompact_closedBall _ _).diff (unit_open F cf hi ho)
    saturated := by
      intro x hx y pos neg
      have box := transfer (x := x) (y := y) (r := R)
        (fun q m => pos (.inr ⟨q,m⟩)) (fun q m => neg (.inr ⟨q,m⟩))
      exact exterior_cells cf hi ho hs cover hx (box hx.1)
        (fun q m => pos (.inl ⟨q,m⟩)) (fun q m => neg (.inl ⟨q,m⟩)) }
  obtain ⟨J,fj,B,reg,mark,_⟩ := A.mark_hulls poly
  exact ⟨J,fj,B,reg,mark⟩

end
end WeakSakuma
end
