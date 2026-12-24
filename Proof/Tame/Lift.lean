module

public import Tame.Statement
public import Tame.Model
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model
noncomputable section

def cyclicIndex : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 1
  | 2 => 0
  | 3 => 3
  | 4 => 2
  | 5 => 5

end
end Tame.Lift

namespace Tame.Ray.Box
open Lift

def modelToCyclic : Fin 6 → Fin 6 := ![2,1,4,3,0,5]

@[simp] theorem cyclicIndex_modelToCyclic (i : Fin 6) :
    cyclicIndex (modelToCyclic i) = i := by fin_cases i <;> rfl

theorem modelToCyclic_injective : Function.Injective modelToCyclic :=
  (show Function.LeftInverse cyclicIndex modelToCyclic from cyclicIndex_modelToCyclic).injective

end Tame.Ray.Box

namespace Tame.Lift
open Model
noncomputable section

theorem cyclicIndex_bijective : Function.Bijective cyclicIndex :=
  Finite.surjective_iff_bijective.mp fun i =>
    ⟨_,Ray.Box.cyclicIndex_modelToCyclic i⟩

def toSpace (q : Point) : Space := !₂[q.1,q.2.1,q.2.2]

def modelSpaceVertex (p : ℝ) (v w : Point) (r : Fin 6) : Space :=
  toSpace (vertex p v w r)

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] (A U W Z : E) (p : ℝ)

def frameMap : Space →ᵃ[ℝ] E :=
  let O := (1/2 : ℝ) • (A + U)
  let B := (1-p) • W + p • Z
  AffineMap.const ℝ Space O +
    ((EuclideanSpace.projₗ 0).smulRight (B-O) +
     (EuclideanSpace.projₗ 1).smulRight (Z-W) +
     (EuclideanSpace.projₗ 2).smulRight ((1/2 : ℝ) • (A-U)) :
        Space →ₗ[ℝ] E).toAffineMap

theorem frameMap_apply (q : Point) :
    frameMap A U W Z p (toSpace q) =
      (1/2 : ℝ) • (A + U) +
      (q.1 • ((1-p) • W + p • Z - (1/2 : ℝ) • (A + U)) +
       q.2.1 • (Z-W) + q.2.2 • ((1/2 : ℝ) • (A-U))) := by
  rfl

theorem frameMap_relative (x : Space) (P : E) :
    frameMap A U W Z p x - P =
      (-((x 0-1+x 2)/2)) • (U-P) + (p*x 0+x 1) • (Z-P) +
      ((1-p)*x 0-x 1) • (W-P) - ((x 0-1-x 2)/2) • (A-P) := by
  change (1/2 : ℝ) • (A + U) +
    (x 0 • ((1-p) • W + p • Z - (1/2 : ℝ) • (A + U)) +
     x 1 • (Z-W) + x 2 • ((1/2 : ℝ) • (A-U))) - P = _
  module

theorem frameMap_mem (M : Submodule ℝ E) (x : Space) (P : E)
    (a : A-P ∈ M) (u : U-P ∈ M) (w : W-P ∈ M) (z : Z-P ∈ M) :
    frameMap A U W Z p x - P ∈ M := by
  rw [frameMap_relative]
  exact M.sub_mem (M.add_mem (M.add_mem (M.smul_mem _ u) (M.smul_mem _ z))
    (M.smul_mem _ w)) (M.smul_mem _ a)

def framePoints (v w : Point) : Fin 6 → E :=
  ![frameMap A U W Z p (toSpace v), U, Z, W, A, frameMap A U W Z p (toSpace w)]

theorem frameMap_projection (v w : Point) (r : Fin 6) :
    frameMap A U W Z p (modelSpaceVertex p v w r) = framePoints A U W Z p v w r := by
  revert r
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨rfl, show frameMap A U W Z p (toSpace (0,0,-1)) = U from ?_,
    show frameMap A U W Z p (toSpace (1,1-p,0)) = Z from ?_,
    show frameMap A U W Z p (toSpace (1,-p,0)) = W from ?_,
    show frameMap A U W Z p (toSpace (0,0,1)) = A from ?_, rfl⟩
  all_goals apply sub_eq_zero.mp; rw [frameMap_relative]; simp [toSpace]

end

end
end Tame.Lift

namespace Tame.Model
open Lift

theorem row_equations (p b d : ℝ)
    (v w : Point) (h : Fin 6 → ℝ) :
    row (fun i => (changed p b d v w i).1) h = (frame p h v - h 0)/b ∧
    row (fun i => (changed p b d v w i).2) h = (frame p h w - h 5)/d := by
  have eval (q : Point) :
      frame p h q = -((q.1-1+q.2.2)/2)*h 1 + (p*q.1+q.2.1)*h 2 +
        ((1-p)*q.1-q.2.1)*h 3 - ((q.1-1-q.2.2)/2)*h 4 := by
    have e := frameMap_relative (h 4) (h 1) (h 3) (h 2) p (toSpace q) 0
    simp only [sub_zero] at e
    exact e
  simp only [row,changed,zero_mul,zero_add,add_zero,eval,div_mul_eq_div_div,← neg_div,
    div_mul_eq_mul_div,one_mul,← add_div,← sub_div,and_true]

theorem kernel_iff_frame (p b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)
    (v w : Point) (h : Fin 6 → ℝ) :
    kernel (changed p b d v w) h ↔ frame p h v = h 0 ∧ frame p h w = h 5 := by
  obtain ⟨r,u⟩ := row_equations p b d v w h
  simp only [kernel, r, u, div_eq_zero_iff, hb, hd, or_false, sub_eq_zero]

end Tame.Model

namespace Tame.Lift
open Model
noncomputable section

theorem scalar_of_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    {h : Fin 6 → ℝ} (ker : kernel (changed p b d v w) h) :
    ∃ a : Space →ᵃ[ℝ] ℝ, ∀ r, a (modelSpaceVertex p v w r) = h r := by
  obtain ⟨a,z⟩ := (kernel_iff_frame p b d hb hd v w h).mp ker
  refine ⟨frameMap (h 4) (h 1) (h 3) (h 2) p, ?_⟩
  simp only [frameMap_projection, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨a, rfl, rfl, rfl, rfl, z⟩

def Transverse (P : Fin 6 → Space) (n : Space) (i j k : Fin 6) : Prop :=
  Submodule.span ℝ {P j - P i, P k - P i, n} = ⊤

def InPlane (P : Fin 6 → Space) (i j k l : Fin 6) : Prop :=
  P l - P i ∈ Submodule.span ℝ {P j - P i, P k - P i}

theorem invertible_lift {Q P : Fin 6 → Space} {n : Space} {h : Fin 6 → ℝ}
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse P n i j k) (plane : InPlane P i j k l)
    (g : Space →ᵃ[ℝ] Space) (eq : ∀ r, g (Q r) = P r + h r • n) :
    Function.Bijective g := by
  let R := LinearMap.range g.linear
  have mem (r : Fin 6) : P r + h r • n - P i ∈ R := by
    refine ⟨Q r - Q i, ?_⟩
    have he := g.linear_apply_vsub (Q r) (Q i)
    rwa [vsub_eq_sub, vsub_eq_sub, eq r, eq i, hi, zero_smul, add_zero] at he
  have mj : P j - P i ∈ R := by simpa only [hj,zero_smul,add_zero] using mem j
  have mk : P k - P i ∈ R := by simpa only [hk,zero_smul,add_zero] using mem k
  have ml : P l - P i ∈ R := by
    obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp plane
    exact e ▸ R.add_mem (R.smul_mem a mj) (R.smul_mem b mk)
  have mn : n ∈ R := by
    apply (R.smul_mem_iff hl).mp
    have e : P l + h l • n - P i - (P l - P i) = h l • n := by abel
    exact e ▸ R.sub_mem (mem l) ml
  have full : R = ⊤ := by
    apply top_unique
    unfold Transverse at span
    rw [← span]
    apply Submodule.span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨mj,Set.insert_subset_iff.mpr ⟨mk,Set.singleton_subset_iff.mpr mn⟩⟩
  have sur : Function.Surjective g.linear := LinearMap.range_eq_top.mp full
  exact g.linear_bijective_iff.mp ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩

theorem of_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    {h : Fin 6 → ℝ} (ker : kernel (changed p b d v w) h)
    (f : Space →ᵃ[ℝ] Space) (n : Space)
    {P : Fin 6 → Space} (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse P n i j k) (plane : InPlane P i j k l) :
    ∃ e : Space ≃ᵃ[ℝ] Space, ∀ r, e (modelSpaceVertex p v w r) = P r + h r • n := by
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd ker
  let L := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n
  let g := f + L.toAffineMap.comp a
  have eq (r) : g (modelSpaceVertex p v w r) = P r + h r • n := by
    change f (modelSpaceVertex p v w r) + a (modelSpaceVertex p v w r) • n = _
    rw [proj,ha]
  exact ⟨AffineEquiv.ofBijective (invertible_lift hi hj hk hl span plane g eq),eq⟩

structure Dependence (f : Fin 6 → ℝ × ℝ) (sg : Fin 6 → ℝ) (u v w : Fin 6) where
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  a : ℝ
  b : ℝ
  c : ℝ
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  su : sg u ≠ 0
  sv : sg v ≠ 0
  sw : sg w ≠ 0
  relation : (a * sg u) • (orient u • f u) +
    (b * sg v) • (orient v • f v) + (c * sg w) • (orient w • f w) = 0

namespace Dependence
variable {f : Fin 6 → ℝ × ℝ} {sg : Fin 6 → ℝ} {u v w : Fin 6}
    (d : Dependence f sg u v w)

def height (i : Fin 6) :=
  if i = u then d.a * sg i else if i = v then d.b * sg i else if i = w then d.c * sg i else 0

theorem support (i : Fin 6) (hu : i ≠ u) (hv : i ≠ v) (hw : i ≠ w) : d.height i = 0 := by
  simp [height,hu,hv,hw]

theorem at_u : d.height u = d.a * sg u := by simp [height]
theorem at_v : d.height v = d.b * sg v := by simp [height,d.uv.symm]
theorem at_w : d.height w = d.c * sg w := by simp [height,d.uw.symm,d.vw.symm]

theorem ne_u : d.height u ≠ 0 := by rw [d.at_u]; exact mul_ne_zero d.pa.ne' d.su
theorem ne_v : d.height v ≠ 0 := by rw [d.at_v]; exact mul_ne_zero d.pb.ne' d.sv
theorem ne_w : d.height w ≠ 0 := by rw [d.at_w]; exact mul_ne_zero d.pc.ne' d.sw

theorem same_sign (i : Fin 6) (h : d.height i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ d.height i = r * sg i := by
  by_cases hu : i = u
  · subst i; exact ⟨_, d.pa, d.at_u⟩
  by_cases hv : i = v
  · subst i; exact ⟨_, d.pb, d.at_v⟩
  by_cases hw : i = w
  · subst i; exact ⟨_, d.pc, d.at_w⟩
  exact (h (d.support i hu hv hw)).elim

private theorem row_three (r : Fin 6 → ℝ) :
    row r d.height = d.a * sg u * (orient u * r u) +
      d.b * sg v * (orient v * r v) + d.c * sg w * (orient w * r w) := by
  rw [row_sum, ← Finset.sum_subset (Finset.subset_univ ({u,v,w} : Finset (Fin 6)))]
  · rw [Finset.sum_insert (by simp [d.uv, d.uw]), Finset.sum_pair d.vw,
        d.at_u, d.at_v, d.at_w, add_assoc]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [d.support i hi.1 hi.2.1 hi.2.2, zero_mul]

theorem kernel : Model.kernel f d.height := by
  rw [Model.kernel, d.row_three, d.row_three]
  exact ⟨congrArg Prod.fst d.relation, congrArg Prod.snd d.relation⟩

end Dependence

end
end Tame.Lift

end
