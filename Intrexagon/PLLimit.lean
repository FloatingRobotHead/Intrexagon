module

public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Filter Topology Set Metric
noncomputable section

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def Pieces (f : U → V) : Prop :=
  ∀ K : Set U, IsCompact K → ∃ s : Set (U →ᵃ[ℝ] V),
    s.Finite ∧ ∀ x ∈ K, ∃ a ∈ s, f x = a x

theorem Pieces.single (a : U →ᵃ[ℝ] V) : Pieces a :=
  fun K _ => ⟨{a},finite_singleton _,fun _ _ => ⟨a,rfl,rfl⟩⟩

theorem Pieces.comp {f : U → V} {g : V → W} (q : Pieces g) (p : Pieces f)
    (c : Continuous f) : Pieces (g ∘ f) := by
  intro K k
  obtain ⟨s,fs,a⟩ := p K k
  obtain ⟨t,ft,b⟩ := q _ (k.image c)
  refine ⟨image2 (fun x y => y.comp x) s t,fs.image2 _ ft,?_⟩
  intro x hx
  obtain ⟨u,hu,e⟩ := a x hx
  obtain ⟨v,hv,d⟩ := b (f x) (mem_image_of_mem f hx)
  exact ⟨v.comp u,mem_image2.mpr ⟨u,hu,v,hv,rfl⟩,d.trans (congrArg v e)⟩

theorem Pieces.choose {f g h : U → V} (p : Pieces f) (q : Pieces g)
    (r : ∀ x, h x = f x ∨ h x = g x) : Pieces h := by
  intro K k
  obtain ⟨s,fs,a⟩ := p K k
  obtain ⟨t,ft,b⟩ := q K k
  refine ⟨s ∪ t,fs.union ft,?_⟩
  intro x hx
  rcases r x with e|e
  · obtain ⟨u,hu,d⟩ := a x hx
    exact ⟨u,Or.inl hu,e.trans d⟩
  obtain ⟨u,hu,d⟩ := b x hx
  exact ⟨u,Or.inr hu,e.trans d⟩

def Both (f : U ≃ₜ V) : Prop := Pieces f ∧ Pieces f.symm

def pair (f : U ≃ₜ V) : C(U,V) × C(V,U) :=
  (⟨f,f.continuous⟩,⟨f.symm,f.symm.continuous⟩)

variable {f : U ≃ₜ V} {g : V ≃ₜ W}

theorem Both.symm (p : Both f) : Both f.symm := ⟨p.2,p.1⟩

theorem Both.trans (p : Both f) (q : Both g) : Both (f.trans g) :=
  ⟨q.1.comp p.1 f.continuous,p.2.comp q.2 g.symm.continuous⟩

theorem linear (A : U ≃L[ℝ] V) : Both A.toHomeomorph :=
  ⟨Pieces.single A.toLinearEquiv.toLinearMap.toAffineMap,
   Pieces.single A.symm.toLinearEquiv.toLinearMap.toAffineMap⟩

end
end Tame.PL

end
