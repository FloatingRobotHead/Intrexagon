module
public import WeakSakuma
public import Intrexagon.PolyRules
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {D : Set B} {f : B → ℝ}

theorem frac_mem (t) : Int.fract t ∈ Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem frac_form (p : Form D f) (k : IsCompact D) : Form D (Int.fract ∘ f) := by
  have h : ((fun x => ⌊f x⌋) '' D).Finite := by
    obtain ⟨A,n,w⟩ := p
    have r (a : B →ᵃ[ℝ] ℝ) : ((fun x => ⌊a x⌋) '' D).Finite := by
      have y := (k.image a.continuous_of_finiteDimensional).isBounded
      obtain ⟨b,i⟩ := y.subset_closedBall 0
      apply (finite_Icc ⌊-b⌋ ⌊b⌋).subset
      rintro _ ⟨x,m,rfl⟩
      have j := i (mem_image_of_mem a m)
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at j
      exact ⟨Int.floor_mono j.1,Int.floor_mono j.2⟩
    apply (n.biUnion (fun a _ => r a)).subset
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨a,i,j⟩ := w x m
    exact mem_biUnion i ⟨x,m,by simp [j]⟩
  let P := (fun x => ⌊f x⌋) '' D
  have := h.fintype
  have v : Form D (fun x => (⌊f x⌋ : ℝ)) :=
    Writes.select (fun i : P => fun _ => (i.val : ℝ)) (fun _ => Writes.const _ _ _)
      (fun x m => ⟨⟨_,mem_image_of_mem _ m⟩,rfl⟩)
  exact p.sub v

theorem rim_form (p : Form D f) (k : IsCompact D) :
    Form D (fun x => rim (modOne (f x))) := by
  have t := (frac_form p k).mul 4
  have c := Writes.const D id (1:ℝ)
  have u := c.sub t
  have v := t.sub (Writes.const D id (3:ℝ))
  have a := c.sub u.abs
  have b := c.sub v.abs
  refine ((u.sub a).prod (u.add a)).either ((v.add b).prod (v.sub b)) ?_
  intro x _
  have e : rim (modOne (f x)) = squareParam (Int.fract (f x)) :=
    (congrArg rim (show modOne (Int.fract (f x)) = modOne (f x)
      from AddCircle.coe_fract _).symm).trans (square_apply (frac_mem _))
  exact (le_total (Int.fract (f x)) (1/2)).imp
    (fun h => e.trans (square_upper h)) (fun h => e.trans (square_lower h))

theorem rim_unit : Form (Icc (0:ℝ) 1) (rim ∘ modOne) :=
  rim_form (Writes.ident _ id) isCompact_Icc

end
end Tame.Poly
end
