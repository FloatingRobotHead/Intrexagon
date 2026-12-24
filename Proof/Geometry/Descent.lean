module
public import Collisions
public import Laminar

@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X}

structure Upstairs (p : ConnectedCover X) (a : T → X) (U : Set X) where
  d : StandardDisk → p.E
  emb : IsClosedEmbedding d
  edge : ∀ s, p.q (d (diskBoundary s)) = a s
  inside : ∀ z : StandardDisk, ‖z.val‖ < 1 → p.q (d z) ∈ U

namespace Upstairs
variable (D : Upstairs p a U)
def shadow := p.q ∘ D.d

omit [T2Space X] in
theorem continuous : Continuous D.shadow := p.cov.continuous.comp D.emb.continuous

omit [T2Space X] in
theorem locally : IsLocallyInjective D.shadow :=
  local_comp D.emb.continuous (fun _ =>
    ⟨univ,isOpen_univ,mem_univ _,D.emb.injective.injOn⟩)
    p.cov.isLocalHomeomorph.isLocallyInjective

end Upstairs
end

section
variable {D : Type} [TopologicalSpace D] {A S : Stage D}

theorem rim_at_level (q : Projection S A) (l : T → D) (O : Set S.X)
    (ia : Injective (S.f ∘ l)) (oa : ∀ s, S.f (l s) ∉ O) :
    Injective (A.f ∘ l) ∧ ∀ s, (A.f ∘ l) s ∉ regularPart q.q O :=
  ⟨fun {s t} e => ia ((q.proj _).symm.trans ((congrArg q.q e).trans (q.proj _))),
   fun s h => oa s (by rw [← q.proj]; exact h.1)⟩

end
end
end WeakSakuma
end
