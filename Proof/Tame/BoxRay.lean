module

public import Tame.Annulus

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Metric Filter Topology
open scoped OnePoint
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {P : Type*} [TopologicalSpace P] {R : Base τ × P → ℝ → Space}

def slice (R : Base τ × P → ℝ → Space) (u : P) (z : Base τ) := R (z,u)

def marks (C : Set (Base τ × Time)) (R : Base τ × P → ℝ → Space)
    (f : Base τ → ℝ) : Set (Base τ × P) :=
  {p | p.1 ∈ marked K C (slice R p.2) f}

theorem marks_closed [CompactSpace P] [T2Space P] {C : Set (Base τ × Time)}
    (hC : IsClosed C) (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (cR : Continuous R.uncurry) : IsClosed (marks K C R f) := by
  let π (p : (Base τ × P) × Time) := (p.1.1,p.2)
  have cπ : Continuous π := continuous_fst.fst.prodMk continuous_snd
  let E := hitSet (π ⁻¹' C) (travel K ∘ π) R (f ∘ Prod.fst) (lastStation K)
  have compact : IsCompact E :=
    compact_hits (hC.preimage cπ) ((travel_continuous K).comp cπ) cR
      (hf.continuous.comp continuous_fst) (fun p => (hf.bounds p.1).1.le) _
  have eq : marks K C R f = Prod.fst '' E := by
    ext p
    change p.1 ∈ marked K C (slice R p.2) f ↔ _
    rw [marked_iff]
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨(p,r),⟨hr,h⟩,rfl⟩
    · rintro ⟨⟨p,r⟩,⟨hr,h⟩,rfl⟩
      exact ⟨r,hr,h⟩
  rw [eq]
  exact (compact.image continuous_fst).isClosed

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ} {u : X → P}

end
end Tame.Ray.Box

end
