module
public import StarTower
public import SurfaceGlue
public import BoundaryPush

@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial Terminal
noncomputable section

section Regularity
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def regularPart (q : X → Y) (O : Set Y) : Set X :=
  {x | q x ∈ O ∧ ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ q = e}

theorem regularPart_open {q : X → Y} (cq : Continuous q) {O : Set Y} (hO : IsOpen O) :
    IsOpen (regularPart q O) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨h,e,he,eq⟩
  exact ⟨q ⁻¹' O ∩ e.source,fun y hy => ⟨hy.1,e,hy.2,eq⟩,
    (hO.preimage cq).inter e.open_source,h,he⟩

theorem regularPart_down {q : X → Y} {p : Z → X} (cq : Continuous q)
    (iq : IsLocallyInjective q) (cp : Continuous p) (O : Set Y) :
    MapsTo p (regularPart (q ∘ p) O) (regularPart q O) := by
  rintro z ⟨ho,e,hz,eq⟩
  refine ⟨ho,?_⟩
  let s : e.target → X := fun y => p (e.symm y.val)
  have cs : Continuous s := cp.comp (continuousOn_iff_continuous_restrict.mp e.continuousOn_invFun)
  have sec (y : e.target) : q (s y) = y.val := by
    change (q ∘ p) (e.symm y.val) = _
    rw [eq,e.right_inv y.property]
  let y : e.target := ⟨e z,e.map_source hz⟩
  have atZ : s y = p z := congrArg p (e.left_inv hz)
  rw [← atZ]
  exact chart_at_section cq iq cs sec y (by rw [e.open_target.interior_eq]; exact y.property)

end Regularity

def Spans {X : Type} [TopologicalSpace X] (a : T → X) (U : Set X) : Prop :=
  ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ (∀ s, d (diskBoundary s) = a s) ∧
    ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U

end
end WeakSakuma
end
