module

public import Intrexagon.WeakPatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support Ray
noncomputable section

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y} {P : Y → Space}
  {J : Camera} {K : Knot} {S : Set ℝ}

def Stays (K : Knot) (P : Y → Space) (r : Y) :=
  ∀ H ∈ planes K, P r ∈ H → ∀ᶠ q in 𝓝 r, P q ∈ H

theorem stays (K : Knot) (c : Continuous P) : ∀ᶠ r in residual Y, Stays K P r := by
  unfold Stays
  refine (eventually_countable_ball (countable_planes K)).mpr ?_
  intro Q mq
  have cl : IsClosed Q := by
    obtain ⟨H,b,_,_,rfl,_⟩ := mq
    exact isClosed_eq H.continuous continuous_const
  exact Generic.persists (cl.preimage c)

theorem EscapesLines.not_axis (l : EscapesLines P) (r : Y) (n : Space) :
    ¬ ∀ᶠ q in 𝓝 r, P q ∈ axisLine (P r) n := by
  intro e
  obtain ⟨U,sub,o,m⟩ := mem_nhds_iff.mp e
  obtain ⟨q,mq,f⟩ := l U o ⟨r,m⟩ (P r) n
  exact f (sub mq)

theorem axis_direction (a : Faithful J) {m d : ℝ} (ne : m ≠ 0 ∨ d ≠ 0) :
    ∃ n : Space, ∀ z, J.Y z = 0 → normal J m d z = 0 → z ∈ Submodule.span ℝ {n} := by
  rcases ne with m0|d0
  · obtain ⟨n,e⟩ := a.direction (-d/m)
    refine ⟨n,fun z yz b => Submodule.mem_span_singleton.mpr ⟨J.L z,e z yz ?_⟩⟩
    simp only [normal,sub_apply,smul_apply,smul_eq_mul,yz] at b
    field_simp
    linarith only [b]
  let R : Camera := ⟨J.X,J.L,J.Y⟩
  have f : Faithful R := fun i x l y => a i l x y
  obtain ⟨n,e⟩ := f.direction (-m/d)
  refine ⟨n,fun z yz b => Submodule.mem_span_singleton.mpr ⟨J.X z,e z yz ?_⟩⟩
  simp only [normal,sub_apply,smul_apply,smul_eq_mul,yz] at b
  change J.L z = -m/d * J.X z
  field_simp
  linarith only [b]

theorem Stays.avoids (p : Stays K (K.curve ∘ ξ) r) (l : EscapesLines (K.curve ∘ ξ))
    (a : Faithful J) (flat : ∀ q, J.Y (K.curve (ξ q) - K.curve (ξ r)) = 0)
    (off : ∀ i ∈ S, (proj J K (ξ r) i).2 ≠ 0) :
    Avoids J K (ξ r) S := by
  intro m d listed i mi e
  have ne : m ≠ 0 ∨ d ≠ 0 := by
    by_contra! bad
    have same : J.Y (K.curve i) = J.Y (K.curve (ξ r)) := by
      simpa [normal,bad.1,bad.2] using e
    exact off i mi (by simp [proj,ray,same])
  obtain ⟨n,b⟩ := axis_direction a ne
  apply l.not_axis r n
  filter_upwards [p _ listed (show normal J m d (K.curve (ξ r)) = _ from rfl)] with q u
  apply b _ (flat q)
  rw [map_sub]
  exact sub_eq_zero.mpr u

end
end Tame.Graph

end
