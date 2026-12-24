module

public import Intrexagon.BrownSphere

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {G : (X → ℝ) → X → Prop}
    {f g : X → ℝ} {U V : Set X} {x : X}

structure Choices (G : (X → ℝ) → X → Prop) : Prop where
  around : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, G f y
  change : ∀ {x f g}, G f x → f =ᶠ[𝓝 x] g → G g x
  flip : ∀ {x f}, G f x → G (-f) x
  unique : ∀ {x f g}, G f x → G g x → f =ᶠ[𝓝 x] g ∨ f =ᶠ[𝓝 x] -g
  distinct : ∀ {x f}, G f x → ¬ f =ᶠ[𝓝 x] -f

def Valid (G : (X → ℝ) → X → Prop) (f : X → ℝ) (U : Set X) := ∀ x ∈ U, G f x

namespace Choices
variable (s : Choices G)
include s

theorem through (c : IsPreconnected U) (p : Valid G f U) (q : Valid G g U)
    (m : x ∈ U) (eq : f =ᶠ[𝓝 x] g) : EqOn f g U := by
  have a (u v : X → ℝ) : IsOpen {y | u =ᶠ[𝓝 y] v} :=
    isOpen_iff_mem_nhds.mpr fun _ t => Filter.Eventually.eventually_nhds t
  let A := {y | f =ᶠ[𝓝 y] g}
  let B := {y | f =ᶠ[𝓝 y] -g}
  have b : IsOpen B := a _ _
  have d : U ⊆ A ∪ B := fun y t => s.unique (p y t) (q y t)
  have no {y} (t : y ∈ U) (h : y ∈ A) (w : y ∈ B) : False :=
    s.distinct (q y t) (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm h) w)
  intro y t
  by_cases j : y ∈ A
  · exact Filter.EventuallyEq.eq_of_nhds j
  have k : y ∈ B := (d t).resolve_left j
  obtain ⟨z,u,v,w⟩ := c A B (a _ _) b d ⟨x,m,eq⟩ ⟨y,t,k⟩
  exact (no u v w).elim

theorem align (c : IsPreconnected (U ∩ V)) (p : Valid G f U) (q : Valid G g V)
    (m : x ∈ U ∩ V) : ∃ b, Valid G b V ∧ EqOn f b (U ∩ V) := by
  have i : Valid G f (U ∩ V) := fun y t => p y t.1
  rcases s.unique (p x m.1) (q x m.2) with e|e
  · exact ⟨g,q,s.through c i (fun y t => q y t.2) m e⟩
  exact ⟨-g,fun y t => s.flip (q y t),s.through c i (fun y t => s.flip (q y t.2)) m e⟩

theorem join (o : IsOpen U) (w : IsOpen V) (c : IsPreconnected (U ∩ V))
    (p : Valid G f U) (q : Valid G g V) (m : x ∈ U ∩ V) :
    ∃ b, Valid G b (U ∪ V) ∧ EqOn b f U := by
  classical
  obtain ⟨j,d,e⟩ := s.align c p q m
  let b (y : X) := if y ∈ U then f y else j y
  have l : EqOn b f U := fun _ t => ite_eq_left t
  have r : EqOn b j V := by
    intro y t
    by_cases a : y ∈ U
    · exact (l a).trans (e ⟨a,t⟩)
    exact ite_eq_right a
  refine ⟨b,?_,l⟩
  rintro y (t|t)
  · exact s.change (p _ t) ((eventually_mem_set.mpr (o.mem_nhds t)).mono fun _ a => (l a).symm)
  exact s.change (d _ t) ((eventually_mem_set.mpr (w.mem_nhds t)).mono fun _ a => (r a).symm)

end Choices
end
end Tame.Sides

end
