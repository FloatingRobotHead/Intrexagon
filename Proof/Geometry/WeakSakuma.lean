module

public import Exchange

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

namespace Crossing

def north (p : T × I) : T × I × I := (p.1,lo p.2,hi p.2)
def east (p : T × I) : T × I × I := (p.1,hi p.2,lo p.2)

theorem lo_strict : StrictMono lo :=
  fun a b e => div_lt_div_of_pos_right (show a.val < b.val from e) two_pos

theorem strips :
    IsEmbedding north ∧ IsEmbedding east ∧ Disjoint (range north) (range east) := by
  have l : Continuous lo := (continuous_subtype_val.div_const (2:ℝ)).subtype_mk _
  have h : Continuous hi :=
    ((continuous_const.add continuous_subtype_val).div_const (2:ℝ)).subtype_mk _
  have c : Continuous north :=
    continuous_fst.prodMk ((l.comp continuous_snd).prodMk (h.comp continuous_snd))
  have emb := (c.isClosedEmbedding (fun _ _ e => Prod.ext (congrArg (@Prod.fst T (I × I)) e)
    (lo_strict.injective (congrArg (fun z => z.2.1) e)))).isEmbedding
  let flip := (Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)
  refine ⟨emb,flip.isEmbedding.comp emb,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,eq⟩
  have lt (t : I) : lo t < hi t :=
    div_lt_div_of_pos_right (lt_add_of_pos_left t.val zero_lt_one) two_pos
  have k : (east q).2.2 < (east q).2.1 := lt q.2
  rw [eq] at k
  exact (lt p.2).not_ge k.le

end Crossing
open Crossing

end
end WeakSakuma
end

@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower
noncomputable section

theorem local_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → Z} (cf : Continuous f) (hf : IsLocallyInjective f)
    (hg : IsLocallyInjective g) : IsLocallyInjective (g ∘ f) := by
  intro x
  obtain ⟨V,op,hv,iv⟩ := hg (f x)
  obtain ⟨U,ou,hu,iu⟩ := hf x
  exact ⟨U ∩ f ⁻¹' V,ou.inter (op.preimage cf),⟨hu,hv⟩,
    fun _ a _ b eq => iu a.1 b.1 (iv a.2 b.2 eq)⟩

theorem chart_at_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (cq : Continuous q) (iq : IsLocallyInjective q)
    {V : Set Y} {s : V → X} (cs : Continuous s) (sec : ∀ y, q (s y) = y.val)
    (y : V) (hy : y.val ∈ interior V) :
    ∃ e : OpenPartialHomeomorph X Y, s y ∈ e.source ∧ q = e := by
  obtain ⟨W,op,mem,inj⟩ := iq (s y)
  let u := extend (fun v : V => v.val) s (fun _ => s y)
  have same (v : V) : u v.val = s v := Subtype.val_injective.extend_apply _ _ _
  have cu : ContinuousOn u V := by
    rw [continuousOn_iff_continuous_restrict,show V.domRestrict u = s from funext same]
    exact cs
  let T := interior V ∩ u ⁻¹' W
  have ot : IsOpen T := (cu.mono interior_subset).isOpen_inter_preimage isOpen_interior op
  have eq (v) (hv : v ∈ T) : q (u v) = v := by
    let w : V := ⟨v,interior_subset hv.1⟩
    exact (congrArg q (same w)).trans (sec w)
  have ht : y.val ∈ T := ⟨hy,by rw [mem_preimage,same]; exact mem⟩
  let e : OpenPartialHomeomorph X Y := {
    toFun := q
    invFun := u
    source := W ∩ q ⁻¹' T
    target := T
    map_source' := fun _ h => h.2
    map_target' := fun v h => ⟨h.2,by rw [mem_preimage,eq v h]; exact h⟩
    left_inv' := fun x h => inj (show u (q x) ∈ W from (show q x ∈ T from h.2).2) h.1 (eq _ h.2)
    right_inv' := fun v h => eq v h
    open_source := op.inter (ot.preimage cq)
    open_target := ot
    continuousOn_toFun := cq.continuousOn
    continuousOn_invFun := cu.mono (fun _ h => interior_subset h.1) }
  exact ⟨e,⟨mem,by rw [mem_preimage,sec]; exact ht⟩,rfl⟩

end
end WeakSakuma
end

@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial
noncomputable section

abbrev R3 := ℝ × ℝ × ℝ

theorem r3_dim : 3 ≤ Module.finrank ℝ R3 := by norm_num [R3]

variable {F : Domain → R3}

end
end WeakSakuma
end
