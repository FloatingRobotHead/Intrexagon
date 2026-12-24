module

public import ConeTags
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Topology Metric
noncomputable section
variable {B E : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set B}

omit [NormedSpace ℝ E] in
theorem open_family (hc : IsCompact S) {P : Set (B × E)} (op : IsOpen P) :
    IsOpen {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} := by
  have cont : Continuous (fun g : C(B,E) => (ContinuousMap.id B).prodMk g) :=
    ContinuousMap.continuous_prodMk.comp (continuous_const.prodMk continuous_id)
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hc op).preimage cont

theorem open_dense_family (hc : IsCompact S) (hd : IsTotallyDisconnected S)
    {P : Set (B × E)} (op : IsOpen P) (dense : ∀ x ∈ S, Dense {e : E | (x,e) ∈ P}) :
    IsOpen {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} ∧
      Dense {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} := by
  refine ⟨open_family hc op, Metric.dense_iff.mpr ?_⟩
  intro f r hr
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  letI : TotallyDisconnectedSpace S := totallyDisconnectedSpace_subtype_iff.mpr hd
  let U (d : ball (0:E) r) := {x : S | (x.val,f x + d.val) ∈ P}
  have opened (d) : IsOpen (U d) := op.preimage
    (continuous_subtype_val.prodMk ((f.continuous.comp continuous_subtype_val).add continuous_const))
  have cover (x : S) : ∃ d, x ∈ U d := by
    obtain ⟨e,b,good⟩ := Metric.dense_iff.mp (dense x x.property) (f x) r hr
    have small : e - f x ∈ ball (0:E) r := by
      simpa [Metric.mem_ball,dist_eq_norm] using b
    refine ⟨⟨e-f x,small⟩,?_⟩
    change (x.val,f x + (e-f x)) ∈ P
    rwa [add_sub_cancel]
  classical
  obtain ⟨tag,lc,hit⟩ := Continuation.clopen_choice (U := U) (by
    intro x
    obtain ⟨d,mem⟩ := cover x
    exact ⟨d,exists_isClopen_mem_of_isOpen (opened d) mem⟩)
  obtain ⟨s,w,mem,c,p,u,n⟩ := Ray.Box.ConeTest.tag_weights hc tag lc ⟨0,mem_ball_self hr⟩
  let h : C(B,E) := ⟨fun x => ∑ i ∈ s, w i x • i.val,
    continuous_finsetSum _ fun i _ => (c i).smul continuous_const⟩
  refine ⟨f+h,Metric.mem_ball.mpr ((ContinuousMap.dist_lt_iff hr).mpr ?_),?_⟩
  · intro x
    have b : h x ∈ ball (0:E) r := (convex_ball 0 r).sum_mem
      (w := fun i => w i x) (z := fun i => i.val) (fun i _ => p x i) (u x) (fun i _ => i.property)
    simpa [dist_eq_norm,Metric.mem_ball] using b
  intro x hx
  let y : S := ⟨x,hx⟩
  have eq : h x = (tag y).val := by
    change ∑ i ∈ s, w i y.val • i.val = _
    simp [(n y).self_of_nhds,ite_smul,mem]
  change (x,f x + h x) ∈ P
  rw [eq]
  exact hit y

theorem dense_families [CompleteSpace E] {ι : Type*} [Countable ι]
    (S : ι → Set B) (P : ι → Set (B × E)) (hc : ∀ i, IsCompact (S i))
    (hd : ∀ i, IsTotallyDisconnected (S i)) (op : ∀ i, IsOpen (P i))
    (dense : ∀ i, ∀ x ∈ S i, Dense {e : E | (x,e) ∈ P i}) :
    Dense {g : C(B,E) | ∀ i, ∀ x ∈ S i, (x,g x) ∈ P i} := by
  have h := fun i => open_dense_family (hc i) (hd i) (op i) (dense i)
  rw [ofPred_forall]
  exact dense_iInter_of_isOpen (fun i => (h i).1) (fun i => (h i).2)

end
end Tame

end
