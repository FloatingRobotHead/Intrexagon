module

public import StrongAnchorPatch
public import StrongReachOrd

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

theorem Series.pin_witness (series : Series T R) (tiny : ArbitrarilySmall T)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {a : FourPoints} (ha : a ∈ InSection K P)
    (hit : ∀ n, (connectedComponentIn (InSection K P) a ∩ (R n).winners).Nonempty) :
    ∃ I J b, PinnedCone T R P I J b ∧ a 0 ∈ I ∧ a 1 ∈ I ∧ a 2 ∈ J ∧ a 3 ∈ J := by
  let V := connectedComponentIn (InSection K P) a
  have sub : V ⊆ InSection K P := connectedComponentIn_subset _ _
  have hv : IsConnected V := isConnected_connectedComponentIn_iff.mpr ha
  have base (n) : ∃ b : (R n).B, b.val ∈ V ∧ (R n).survives b := by
    obtain ⟨_,hb,b,works,rfl⟩ := hit n
    exact ⟨b,hb,works⟩
  choose b inside works using base
  have contain (n) : ∀ v ∈ connectedComponent (b n), v.val ∈ V := by
    let C := Subtype.val '' connectedComponent (b n)
    have pc : IsPreconnected C :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    obtain ⟨N,op,inc,plane⟩ := (series.marked n).plane_neighborhood hp
    have cl : IsClopen ((Subtype.val : (R n).B → _) ⁻¹' InSection K P) := by
      refine ⟨(section_compact hp).isClosed.preimage continuous_subtype_val,?_⟩
      have e : (Subtype.val : (R n).B → _) ⁻¹' InSection K P = Subtype.val ⁻¹' N :=
        Set.ext fun v => ⟨fun h => inc (fun i => (h i).2),fun h => plane v.val ⟨v.property,h⟩⟩
      rw [e]
      exact op.preimage continuous_subtype_val
    have on : C ⊆ InSection K P := by
      rintro _ ⟨x,hx,rfl⟩
      exact cl.connectedComponent_subset (sub (inside n)) hx
    have start : (b n).val ∈ C := mem_image_of_mem _ mem_connectedComponent
    intro v hv'
    unfold V
    rw [connectedComponentIn_eq (inside n)]
    exact pc.subset_connectedComponentIn start on (mem_image_of_mem _ hv')
  obtain ⟨I,J,hi,hj,ends⟩ :=
    series.sections tiny hp sub hv
      (fun n => ⟨(b n).val,inside n,(b n).property⟩)
  refine ⟨I,J,b,⟨hp,hi,hj,?_,fun n v h => ends _ (contain n v h)⟩,ends _ (mem_connectedComponentIn ha)⟩
  intro n eq
  apply (R n).survives_universal (series.marked n).reg (works n) eq
  exact fun z hz => (series.marked n).all_on hp z (fun i => (sub (contain n _ hz) i).2)

end
end Tame.Ray.Box

end
