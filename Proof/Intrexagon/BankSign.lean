module

public import Intrexagon.BankChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}
open Sides

theorem Split.sign (p : Split S U V) :
    ∃ f : X → ℝ, (∀ x, Signed S f x) ∧ (∀ x ∈ U, f x = 1) ∧ (∀ x ∈ V, f x = -1) := by
  classical
  let f (x : X) := if x ∈ U then (1:ℝ) else if x ∈ V then -1 else 0
  have a (x) (m : x ∈ U) : f x = 1 := ite_eq_left m
  have b (x) (m : x ∈ V) : f x = -1 := by simp [f,disjoint_right.mp p.sep m,m]
  refine ⟨f,fun x => ⟨?_,?_⟩,a,b⟩
  · intro m
    refine ⟨by simp [f,disjoint_right.mp p.miss m,disjoint_right.mp p.swap.miss m],?_,?_⟩
    · intro n
      obtain ⟨y,t,w⟩ := p.left.meet m n
      exact t (a _ w)
    intro n
    obtain ⟨y,t,w⟩ := p.right.meet m n
    exact t (b _ w)
  intro n
  rcases p.out n with m|m
  · exact ⟨Or.inl (a _ m),(p.left.opened.eventually_mem m).mono fun y h => (a y h).trans (a x m).symm⟩
  exact ⟨Or.inr (b _ m),(p.right.opened.eventually_mem m).mono fun y h => (b y h).trans (b x m).symm⟩

theorem open_sign {g : Y → X} (e : IsOpenEmbedding g) {f : X → ℝ} (p : ∀ x, Signed S f x)
    (y : Y) : Signed (g ⁻¹' S) (f ∘ g) y := by
  constructor
  · intro h
    obtain ⟨z,a,b⟩ := (p _).1 h
    refine ⟨z,?_,?_⟩
    · intro n
      obtain ⟨_,k,w⟩ := (a.and_eventually
        (eventually_mem_set.mpr (e.isOpenMap.image_mem_nhds n))).exists
      obtain ⟨t,l,rfl⟩ := w
      exact l k
    intro n
    obtain ⟨_,k,w⟩ := (b.and_eventually
      (eventually_mem_set.mpr (e.isOpenMap.image_mem_nhds n))).exists
    obtain ⟨t,l,rfl⟩ := w
    exact l k
  intro h
  obtain ⟨a,b⟩ := (p (g y)).2 h
  exact ⟨a,(e.continuous.tendsto y).eventually b⟩

end
end Tame.Banks

end
