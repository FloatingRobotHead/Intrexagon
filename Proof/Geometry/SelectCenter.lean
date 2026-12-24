module

public import GenericA
public import CutCenters
public import Tame.Statement
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Tactic.Choose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions
open Set TopologicalSpace

private theorem ker_pair {u v : Space} (ne : u ≠ v) (L : Space →ₗ[ℝ] ℝ)
    (lu : L u = 1) (lv : L v = 1) (H : Space →ₗ[ℝ] ℝ) (hn : H ≠ 0)
    (hu : H u = 0) (hv : H v = 0) : Submodule.span ℝ {u,v} = H.ker := by
  have nz : u ≠ 0 := by intro h; simp [h] at lu
  refine Arc.plane_basis hn hu hv nz ?_
  intro mem
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
  have one : r = 1 := by simpa [lu,lv] using congrArg L hr
  exact ne (by simpa [one] using hr)

theorem select_center {P : Set Space} [ConnectedSpace P] [LocallyConnectedSpace P]
    {V : Set ℝ} (oV : IsOpen V) (neV : V.Nonempty) (f : ℝ → Space)
    (cf : ContinuousOn f V) (hf : ∀ t ∈ V, f t ∈ P)
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ¬ ∀ t ∈ Z, H (f t) = 0)
    (L : Space →ₗ[ℝ] ℝ) (hL : ∀ p ∈ P, L p = 1) :
    ∃ t ∈ V, ∃ d : P, d.val = f t ∧
      (∀ a b c : ↥({d}ᶜ : Set P), connectedComponent a = connectedComponent b ∨
        connectedComponent a = connectedComponent c ∨ connectedComponent b = connectedComponent c) ∧
      (∀ a : ↥({d}ᶜ : Set P), ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → H d = 0 →
        ∃ b ∈ connectedComponent a, H b.val.val ≠ 0) := by
  obtain ⟨E, ec, cuts⟩ := countable_cut_centers_subtype P
  obtain ⟨D, dc, dense⟩ := exists_countable_dense P
  let A := D ∪ E
  letI : Countable A := (dc.union ec).to_subtype
  choose G gn gu gv using fun i : A × A => Arc.plane_through_pair i.1.val.val i.2.val.val
  obtain ⟨t, ht, avoids⟩ := common_time oV neV (fun i t => G i (f t) ≠ 0)
    (fun i => isOpen_ne_fun ((G i).continuous_of_finiteDimensional.comp cf.domRestrict) continuous_const)
    (fun i Z sub op ne => by simpa only [not_forall,exists_prop] using gen Z sub op ne _ (gn i))
  let d : P := ⟨f t, hf t ht⟩
  have away : d ∉ E := by
    intro he
    let p : A := ⟨d, Or.inr he⟩
    exact avoids (p,p) (gu (p,p))
  refine ⟨t, ht, d, rfl, cuts d away, ?_⟩
  intro a H hn hd
  by_contra! flat
  obtain ⟨p, hp, q, hq, dp, dq, ne⟩ := puncture_component_dense_pair dense a
  let i : A × A := (⟨p.val, Or.inl dp⟩, ⟨q.val, Or.inl dq⟩)
  have neq : p.val.val ≠ q.val.val := fun h => ne (Subtype.ext h)
  have eq := ker_pair neq L (hL _ p.val.property) (hL _ q.val.property)
  have same : H.ker = (G i).ker :=
    (eq H hn (flat p hp) (flat q hq)).symm.trans (eq (G i) (gn i) (gu i) (gv i))
  apply avoids i
  change d.val ∈ (G i).ker
  rw [← same]
  exact hd

end Tame.Directions

end
