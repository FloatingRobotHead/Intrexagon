module

public import StrongReachDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section

variable {K : Knot} (D : ConeTest K)

theorem combine_probes (tag : D.B → Probe) (lc : IsLocallyConstant tag) :
    ∃ p : Probe, ∀ z ∈ D.reached p, z ∈ D.reached (tag (D.base z)) := by
  classical
  obtain ⟨s,g,mem,c,_,_,n⟩ := tag_weights D.bcompact tag lc blank
  let F : Field := fun i y => ∑ a ∈ s, g a y.1 • a.val i y
  refine ⟨⟨F,fun i => continuous_finsetSum _ fun a _ =>
    ((c a).comp continuous_fst).smul (a.property i)⟩,?_⟩
  intro z hz
  have near := (((vertices_continuous K D.w).comp continuous_fst).continuousAt
    (x := z.val)).eventually (n (D.base z))
  change z.val ∈ closure {x | ∃ a : ℝ, 0 < a ∧ x ∈ D.shifted F a} at hz
  apply mem_closure_iff_frequently.mpr
  apply ((mem_closure_iff_frequently.mp hz).and_eventually near).mono
  rintro x ⟨⟨a,ha,hx⟩,eq⟩
  refine ⟨a,ha,replaceField hx ?_⟩
  intro i r
  change ∀ a, g a (vertices K D.w x.1) = if a = tag (D.base z) then 1 else 0 at eq
  simp [F,eq,ite_smul,mem]

theorem survives_in (U : Set D.B) (hu : IsClosed U)
    (force : ∀ p : Probe, ∃ z ∈ D.reached p, D.base z ∈ U) :
    ∃ b ∈ U, D.survives b := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  let T (p : Probe) := D.base '' D.reached p ∩ U
  have closed (p) : IsClosed (T p) :=
    ((D.reached_closed p).isCompact.image D.base_cont).isClosed.inter hu
  have must : Continuation.Unavoidable T := by
    intro tag lc
    obtain ⟨p,hp⟩ := D.combine_probes tag lc
    obtain ⟨z,hz,hU⟩ := force p
    exact ⟨D.base z,mem_image_of_mem _ (hp z hz),hU⟩
  obtain ⟨b,hb⟩ := must.component closed
  obtain ⟨x,hx,_,hU⟩ := hb blank
  refine ⟨x,hU,?_⟩
  intro p
  obtain ⟨_,hw,⟨w,target,rfl⟩,_⟩ := hb p
  exact ⟨w,connectedComponent_eq hx ▸ hw,target⟩

end
end Tame.Ray.Box.ConeTest

end
