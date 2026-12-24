module
public import FlatCleared
public import PeakFlat

@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U : Set X}
  {j : Peak → X} {r : Peak → Peak} {g : X → X}

theorem peak_preserves (fj : Finite3 (q ∘ j)) (cj : Continuous (q ∘ j))
    (ij : Injective (q ∘ j)) (fr : Finite3 (Subtype.val ∘ r))
    (inside : ∀ p, g (j p) = j (r p)) (outside : ∀ x, x ∉ interior (range j) → g x = x) :
    KeepsPlanes q g := by
  intro S h
  have flat : FlatCover ((q ∘ j) '' (j ⁻¹' S)) 2 :=
    h.mono (by rintro _ ⟨p,hp,rfl⟩; exact ⟨j p,hp,rfl⟩)
  have p := fr.flat_image (fj.flat_preimage cj ij flat)
  rw [image_comp] at p
  apply (h.union (fj.flat_image p)).mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_cases a : x ∈ range j
  · obtain ⟨u,rfl⟩ := a
    rw [inside]
    exact .inr ⟨r u,⟨u,hx,rfl⟩,rfl⟩
  rw [outside x (fun b => a (interior_subset b))]
  exact .inl ⟨x,hx,rfl⟩

theorem peak_clear [T2Space X] (ej : IsEmbedding j) (fj : Finite3 (q ∘ j))
    (cj : Continuous (q ∘ j)) (ij : Injective (q ∘ j))
    (side : ∀ p, ‖p.val.2‖ < p.val.1 → j p ∉ B)
    (star : ∀ p, j p ∈ U ↔ p.val.1 < 1)
    (int : U ⊆ interior (range j)) (avoid : Disjoint U C) :
    FlatCleared q B C U := by
  let r : Peak → Peak := fun p => ⟨((p.val.1+1)/2,p.val.2),
    p.property.1.trans (by
      rw [le_div_iff₀ zero_lt_two,mul_two]
      exact add_le_add le_rfl p.property.2),by
      rw [div_le_iff₀ zero_lt_two,mul_two]
      exact add_le_add p.property.2 le_rfl⟩
  have cr : Continuous r :=
    ((continuous_subtype_val.fst.add continuous_const).div_const _ |>.prodMk
      continuous_subtype_val.snd).subtype_mk _
  have ir : Injective r := by
    intro p w h
    have t : (p.val.1+1)/2 = (w.val.1+1)/2 := congrArg (fun x : Peak => x.val.1) h
    exact Subtype.ext (Prod.ext (add_right_cancel ((div_left_inj₀ two_ne_zero).mp t)) (congrArg (fun x : Peak => x.val.2) h : (r p).val.2 = (r w).val.2))
  have fr : Finite3 (Subtype.val ∘ r) := by
    have w := Tame.Poly.Writes.ident (univ : Set Peak) Subtype.val
    apply (((w.fst.add (Tame.Poly.Writes.const _ _ 1)).mul (1/2)).prod w.snd).congr
    intro p _
    exact Prod.ext (by change 1/2*(p.val.1+1) = (p.val.1+1)/2; rw [one_div,inv_mul_eq_div]) rfl
  have fixed (p) (h : j p ∉ U) : r p = p := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (p.val.1+1)/2 = p.val.1
    rw [le_antisymm p.property.2 (le_of_not_gt (mt (star p).mpr h)),add_self_div_two]
  obtain ⟨g,eg,inside,outside⟩ := BoundaryPush.extend_box ej cr ir
    (fun p hp => fixed p (fun h => hp (int h)))
  have stays (x) (h : x ∉ U) : g x = x := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inside,fixed p h]
    exact outside x (fun hx => a (interior_subset hx))
  refine ⟨g,eg,peak_preserves fj cj ij fr inside outside,
    fun x hx => stays x (fun h => disjoint_left.mp avoid h hx),?_⟩
  intro x hx
  have off : x ∉ U := by
    intro mem
    obtain ⟨p,rfl⟩ := interior_subset (int mem)
    rw [inside] at hx
    exact side (r p) (p.property.1.trans_lt (left_lt_add_div_two.mpr ((star p).mp mem))) hx
  exact ⟨stays x off,fun h => (off h).elim⟩

end
end WeakSakuma
end
