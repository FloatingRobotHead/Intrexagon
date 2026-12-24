module

public import Intrexagon.DoubleMetric

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F : X → Y} {H : Y ≃ₜ Y} {S : Set Y}

def Simple (F : X → Y) (z : Y) := ∀ x y, F x = z → F y = z → x = y

theorem Simple.lift {G : X → X} {x : X} (c : IsClosedMap F)
    (s : Simple F (F (G x))) (h : ContinuousAt (F ∘ G) x) : ContinuousAt G x := by
  intro U u
  obtain ⟨V,v,o,m⟩ := mem_nhds_iff.mp u
  have k : F (G x) ∉ F '' Vᶜ := by
    rintro ⟨y,i,e⟩
    exact i ((s _ _ rfl e) ▸ m)
  have t := h ((c _ o.isClosed_compl).isOpen_compl.mem_nhds k)
  rw [mem_map] at t ⊢
  refine mem_of_superset t ?_
  intro y n
  apply v
  by_contra l
  exact n (mem_image_of_mem F l)

structure Shift (F : X → Y) (H : Y ≃ₜ Y) (S : Set Y) where
  onto : Surjective F
  cont : Continuous F
  closed : IsClosedMap F
  single : ∀ z ∉ S, Simple F z
  model : Y → (X ≃ₜ X)
  match_fiber : ∀ z, H z ∈ S → ∀ x, F (model z x) = H z ↔ F x = z
  near : ∀ z, H z ∈ S → ∀ᶠ t in 𝓝 z,
    (H t ∈ S → model t = model z) ∧ ∀ x, F x = t → F (model z x) = H t

namespace Shift
variable (d : Shift F H S)
open scoped Classical

def up (x : X) : X :=
  if H (F x) ∈ S then d.model (F x) x else (d.onto (H (F x))).choose

theorem above (x : X) : F (d.up x) = H (F x) := by
  unfold up
  split
  next m => exact (d.match_fiber _ m x).mpr rfl
  exact (d.onto _).choose_spec

theorem onto_up : Surjective d.up := by
  intro y
  let z := H.symm (F y)
  have h : H z = F y := H.apply_symm_apply _
  by_cases m : H z ∈ S
  · let x := (d.model z).symm y
    have l : F x = z := (d.match_fiber _ m x).mp (by simp [x,h])
    exact ⟨x,by simp only [up,l,ite_eq_left m,x,Homeomorph.apply_symm_apply]⟩
  obtain ⟨x,e⟩ := d.onto z
  exact ⟨x,d.single _ m _ _ ((d.above x).trans (congrArg H e)) h.symm⟩

theorem only {x y : X} (e : d.up x = d.up y) (n : F x ∈ S → H (F x) ∈ S) : x = y := by
  have s : F x = F y := H.injective ((d.above x).symm.trans
    ((congrArg F e).trans (d.above y)))
  by_cases m : F x ∈ S
  · have t := n m
    simp only [up,← s,ite_eq_left t] at e
    exact (d.model _).injective e
  exact d.single _ m _ _ rfl s.symm

theorem cont_up : Continuous d.up := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases m : H (F x) ∈ S
  · apply ((d.model (F x)).continuous.continuousAt (x := x)).congr
    filter_upwards [(d.cont.tendsto x).eventually (d.near _ m)] with y t
    by_cases k : H (F y) ∈ S
    · simp only [up,ite_eq_left k,t.1 k]
    exact d.single _ k _ _ (t.2 _ rfl) (d.above y)
  apply Simple.lift d.closed
  · rw [d.above]
    exact d.single _ m
  have e : F ∘ d.up = H ∘ F := funext d.above
  rw [e]
  exact (H.continuous.comp d.cont).continuousAt

end Shift
end
end Tame.Brown

end
