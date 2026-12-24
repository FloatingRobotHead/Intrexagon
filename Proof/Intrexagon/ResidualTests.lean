module

public import Intrexagon.Generic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Generic
open Filter Topology TopologicalSpace Set
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem persists {S : Set X} (h : IsClosed S) :
    ∀ᶠ x in residual X, x ∈ S → S ∈ 𝓝 x := by
  have d : Dense (frontier S)ᶜ := by
    intro x
    rw [closure_compl,interior_frontier h]
    exact id
  filter_upwards [residual_of_dense_open isClosed_frontier.isOpen_compl d] with x hx inS
  exact mem_interior_iff_mem_nhds.mp (show x ∈ interior S from
    (self_sdiff_frontier S) ▸ (show x ∈ S \ frontier S from ⟨inS,hx⟩))

theorem closes {S : Set X} (h : IsOpen S) :
    ∀ᶠ x in residual X, x ∈ closure S → x ∈ S := by
  filter_upwards [persists h.isClosed_compl] with x hx inCl
  by_contra no
  exact (mem_closure_iff_nhds.mp inCl _ (hx no)).elim fun _ m => m.1 m.2

def Approximates (R : X → Y → Prop) (x : X) :=
  ∀ y : Y, (∀ W ∈ 𝓝 y, ∃ᶠ q in 𝓝 x, ∃ w ∈ W, R q w) →
    ∃ᶠ w in 𝓝 y, R x w

theorem approximate [SecondCountableTopology Y] {R : X → Y → Prop}
    (op : ∀ W : Set Y, IsOpen W → IsOpen {q | ∃ w ∈ W, R q w}) :
    ∀ᶠ x in residual X, Approximates R x := by
  obtain ⟨B,c,_,base⟩ := exists_countable_basis Y
  have each : ∀ᶠ x in residual X, ∀ V ∈ B,
      x ∈ closure {q | ∃ w ∈ V, R q w} → ∃ w ∈ V, R x w :=
    (eventually_countable_ball c).mpr fun V hv => closes (op V (base.isOpen hv))
  filter_upwards [each] with x hx y lim
  refine frequently_iff.mpr fun {W} hw => ?_
  obtain ⟨V,vb,yv,vw⟩ := base.mem_nhds_iff.mp hw
  have inc : x ∈ closure {q | ∃ w ∈ V, R q w} := by
    rw [mem_closure_iff_nhds]
    exact fun _ us => frequently_iff.mp (lim _ ((base.isOpen vb).mem_nhds yv)) us
  obtain ⟨w,wv,h⟩ := hx _ vb inc
  exact ⟨w,vw wv,h⟩

theorem Approximates.sequence {R : X → Y → Prop} {x : X} (h : Approximates R x)
    {y : Y} {u : ℕ → X} {v : ℕ → Y} (cx : Tendsto u atTop (𝓝 x))
    (cy : Tendsto v atTop (𝓝 y)) (e : ∀ᶠ n in atTop, R (u n) (v n)) :
    ∃ᶠ w in 𝓝 y, R x w := by
  apply h
  intro W w
  apply cx.frequently
  exact (((cy.eventually w).and e).mono fun i hi => ⟨v i,hi.1,hi.2⟩).frequently

end
end Tame.Generic

end
