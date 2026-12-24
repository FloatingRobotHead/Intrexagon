module

public import StrongBarrierPick
public import StrongReachGlue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

private theorem chart_probe {R : ConeTest K} (chart : Chart D R) (p : Probe)
    (x : D.S) (hx : x ∈ D.reached p) :
    ∃ y ∈ R.reached p, (R.base y).val = (D.base x).val := by
  obtain ⟨hy,eq⟩ := chart.original x.property
  refine ⟨⟨chart.f x.val,hy⟩,?_,eq⟩
  change x.val ∈ closure {z | ∃ a : ℝ, 0 < a ∧ z ∈ D.shifted p.val a} at hx
  apply closure_minimal _ (isClosed_closure.preimage chart.cf) hx
  rintro z ⟨a,pa,hz⟩
  exact subset_closure ⟨a,pa,(chart.moved hz).1⟩

set_option maxHeartbeats 1000000 in
theorem barrier_targets {G : Time → PairLevel} (cg : Continuous G)
    (resp : D.AdjustedMoves f G)
    {ι : Type} (R : ι → ConeTest K)
    (t : ι → Time) (ht : ∀ n, (t n).val ∈ Ioo (0:ℝ) 1)
    (chart : ∀ n, Nonempty (Chart (D.vary f (G (t n))) (R n)))
    (m : ι) {Z : Set FourPoints} (bar : (R m).Removed Z) (budget : D.η = (R m).η)
    (cov : (R m).B ⊆ Covered K)
    (cover : ∀ C ⊆ D.sweep f G, IsCompact C → IsConnected C →
      (∃ q ∈ C, q.2 ∈ Covered K) →
      ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P) :
    ∃ P ∈ Support.planes K, ∃ C ⊆ InSection K P, IsConnected C ∧
      (∀ n, (C ∩ (R n).winners).Nonempty) ∧ (C ∩ ((R m).B \ Z)).Nonempty := by
  classical
  let t₀ := t m
  let mark := Classical.choice (chart m)
  let W : Set StageFrame := {t₀} ×ˢ Z
  let X := D.sweep f G ∪ W
  have cw : IsCompact W := isCompact_singleton.prod bar.compact
  letI : CompactSpace X := isCompact_iff_compactSpace.mp ((D.sweep_compact f cg).union cw)
  let B : Set StageFrame := {t₀} ×ˢ ((R m).B \ Z)
  have cb : IsClosed B := isClosed_singleton.prod bar.closed
  let T : Option (ι × Probe) → Set X
    | none => Subtype.val ⁻¹' B
    | some a => (Subtype.val ⁻¹' W) ∪ {x : X |
      x.val.2 ∈ (fun y : (R a.1).S => ((R a.1).base y).val) '' (R a.1).reached a.2}
  have cl : ∀ a, IsClosed (T a) := by
    rintro (_|a)
    · exact cb.preimage continuous_subtype_val
    letI : CompactSpace (R a.1).S := isCompact_iff_compactSpace.mp (R a.1).compact
    apply (cw.isClosed.preimage continuous_subtype_val).union
    exact (((R a.1).reached_closed a.2).isCompact.image (R a.1).base_cont.subtype_val).isClosed.preimage
      continuous_subtype_val.snd
  let atTime : Option (ι × Probe) → Time
    | none => t₀
    | some a => t a.1
  have interior (a) : (atTime a).val ∈ Ioo (0:ℝ) 1 := by
    cases a with
    | none => exact ht m
    | some a => exact ht _
  let F : Option (ι × Probe) → Probe
    | none => blank
    | some a => a.2
  have force : Continuation.Unavoidable T := by
    intro tag lc
    by_contra! miss
    have fixed (x : X) (hx : x.val ∈ W) : tag x = none := by
      cases eq : tag x with
      | none => rfl
      | some a => exact (miss x (by rw [eq]; exact Or.inl hx)).elim
    obtain ⟨a,x,hg,out,hit⟩ := D.barrier_pick f resp bar mark budget tag lc cg atTime interior
      F none fixed rfl rfl
    let q : X := ⟨(atTime a,vertices K D.w x.val.1),Or.inl ((D.vary f (G (atTime a))).base x).property⟩
    apply miss q
    rw [show tag q = a from hg]
    cases a with
    | none => exact ⟨rfl,mark.base_subset ((D.vary f (G t₀)).base x).property,fun h => out ⟨rfl,h⟩⟩
    | some a =>
      exact Or.inr ((D.vary f (G (t a.1))).chart_probe (Classical.choice (chart a.1)) a.2 x hit)
  obtain ⟨x,all⟩ := force.component cl
  let V := (Subtype.val : X → StageFrame) '' connectedComponent x
  have cv : IsCompact V := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have seen {q : X} (hq : q ∈ connectedComponent x) : q.val.2 ∈ Prod.snd '' V :=
    mem_image_of_mem _ (mem_image_of_mem _ hq)
  have conn : IsConnected V := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  obtain ⟨q,hq,hit⟩ := all none
  have sub : V ⊆ X := by rintro _ ⟨p,_,rfl⟩; exact p.property
  have here : q.val ∈ V := mem_image_of_mem _ hq
  have hB : q.val.2 ∈ (R m).B \ Z := (show q.val ∈ B from hit).2

  have protect (C) (s : C ⊆ D.sweep f G) (c : IsCompact C) (k : IsConnected C)
      (inC : q.val ∈ C) :
      ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P ∧ Disjoint C W := by
    obtain ⟨P,hp,section'⟩ := cover C s c k ⟨q.val,inC,cov hB.1⟩
    refine ⟨P,hp,section',disjoint_left.mpr ?_⟩
    rintro y hy ⟨ht,hz⟩
    have mem : y.2 ∈ (D.vary f (G t₀)).B := by
      rw [← show y.1 = t₀ from ht]
      exact s hy
    have apart := bar.saturated P hp _ section' (k.image _ continuous_snd.continuousOn)
      ⟨y.2,mem_image_of_mem _ hy,mark.base_subset mem,hz⟩
    exact disjoint_left.mp apart (mem_image_of_mem _ inC) hB
  have inc : V ⊆ D.sweep f G := by
    by_contra bad
    obtain ⟨z,hz,out⟩ := not_subset.mp bad
    obtain ⟨A,part,ca,connected,h,y,hy,w⟩ :=
      Continuation.component_leaves_open cv conn (D.sweep_compact f cg).isClosed
        cw.isClosed.isOpen_compl (fun _ m => (sub m.1).resolve_right m.2)
        here (q.property.resolve_right fun h => hB.2 h.2) hz out
    obtain ⟨_,_,_,apart⟩ := protect A (part.trans inter_subset_right) ca connected h
    exact w (disjoint_left.mp apart hy)
  obtain ⟨P,p,section',off⟩ := protect V inc cv conn here
  refine ⟨P,p,Prod.snd '' V,section',conn.image _ continuous_snd.continuousOn,?_,
    ⟨q.val.2,seen hq,hB⟩⟩
  · intro n
    obtain ⟨b,bv,hb⟩ := (R n).survives_in (Subtype.val ⁻¹' (Prod.snd '' V))
      ((cv.image continuous_snd).isClosed.preimage continuous_subtype_val) (by
        intro p
        obtain ⟨q,hq,hq'⟩ := all (some ⟨n,p⟩)
        obtain ⟨z,hz,ez⟩ := hq'.resolve_left (disjoint_left.mp off (mem_image_of_mem _ hq))
        refine ⟨z,hz,?_⟩
        change ((R n).base z).val ∈ Prod.snd '' V
        exact (show ((R n).base z).val = q.val.2 from ez).symm ▸ seen hq)
    exact ⟨b.val,bv,b,hb,rfl⟩

end
end Tame.Ray.Box.ConeTest

end
