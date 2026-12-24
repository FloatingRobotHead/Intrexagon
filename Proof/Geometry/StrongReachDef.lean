module

public import ShapeLimit
public import ConeTags
public import UniversalCone

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Probe := {F : Field // ∀ i, Continuous (F i)}

def blank : Probe := ⟨0,fun _ => continuous_const⟩

def reached (p : Probe) : Set D.S :=
  Subtype.val ⁻¹' closure {z | ∃ a : ℝ, 0 < a ∧ z ∈ D.shifted p.val a}

theorem reached_closed (p : Probe) : IsClosed (D.reached p) :=
  isClosed_closure.preimage continuous_subtype_val

def survives (b : D.B) : Prop :=
  ∀ p : Probe, ∃ z : D.S, D.base z ∈ connectedComponent b ∧ z ∈ D.reached p

def winners : Set FourPoints := Subtype.val '' {b : D.B | D.survives b}

theorem winners_closed : IsClosed D.winners := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  suffices IsClosed {b : D.B | D.survives b} from
    (this.isCompact.image continuous_subtype_val).isClosed
  unfold survives
  rw [ofPred_forall]
  apply isClosed_iInter
  intro p
  have closed := ((D.reached_closed p).isCompact.image
    (ConnectedComponents.continuous_coe.comp D.base_cont)).isClosed
  convert closed.preimage ConnectedComponents.continuous_coe using 1
  ext x
  simp only [mem_preimage,mem_image,Function.comp_apply,ConnectedComponents.coe_eq_coe',
    mem_setOf_eq,and_comm]

end
end Tame.Ray.Box.ConeTest

end
