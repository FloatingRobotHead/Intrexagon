module
public import Piece

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
noncomputable section
variable (S : Skeleton) {L R : Finset (Fin S.f)}

theorem shared_once (dis : Disjoint L R)
    (thin : S.thin (L ∪ R)) {i} (hi : i ∈ S.usedEdges L ∩ S.usedEdges R) :
    (L.filter fun t => i ∈ S.sidesOf t).card = 1 ∧
    (R.filter fun t => i ∈ S.sidesOf t).card = 1 := by
  obtain ⟨l,r⟩ := Finset.mem_inter.mp hi
  obtain ⟨a,ha,al⟩ := Finset.mem_biUnion.mp l
  obtain ⟨b,hb,br⟩ := Finset.mem_biUnion.mp r
  have left : 0 < (L.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,al⟩⟩
  have right : 0 < (R.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,br⟩⟩
  have bound := thin i
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)] at bound
  omega

private theorem potential (E : Finset (Fin S.e)) (x : Vec S.e)
    (vanish : ∀ C ⊆ E, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) → ∑ i ∈ C, x i = 0) :
    ∃ z, ∀ i ∈ E, S.d₀ z i = x i := by
  let d : Vec S.v →ₗ[Bit] Bits E := LinearMap.pi fun i => (readBit i.val).comp S.d₀
  suffices (fun i : ↥E => x i.val) ∈ LinearMap.range d by
    obtain ⟨z,h⟩ := this
    exact ⟨z,fun i hi => congrFun h ⟨i,hi⟩⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨C,rfl⟩ := dual_support φ
  let e := Embedding.subtype (fun i => i ∈ E)
  have sub : C.map e ⊆ E := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have h := vanish _ sub
  simp only [Finset.sum_map] at h
  rw [LinearMap.sum_apply]
  apply h
  intro z
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hz := hφ _ (LinearMap.mem_range_self d z)
  rw [LinearMap.sum_apply] at hz
  exact hz

theorem glue_labels (dis : S.Distinct)
    (u : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R))) {x y : Vec S.e}
    (a : ∀ t ∈ L, S.d₁ x t = 0) (b : ∀ t ∈ R, S.d₁ y t = 0)
    (agree : ∀ i ∈ S.usedEdges L ∩ S.usedEdges R, x i = y i) :
    ∃ z, (∀ i ∈ S.usedEdges L, S.d₀ z i = x i) ∧ ∀ i ∈ S.usedEdges R, S.d₀ z i = y i := by
  let w (i) := if i ∈ S.usedEdges L then x i else y i
  have l (i) (hi : i ∈ S.usedEdges L) : w i = x i := ite_eq_left hi
  have r (i) (hi : i ∈ S.usedEdges R) : w i = y i := by
    unfold w
    split
    · exact agree i (Finset.mem_inter.mpr ⟨by assumption,hi⟩)
    rfl
  have closed (D : Finset (Fin S.f)) (f : Vec S.e) (h : ∀ i ∈ S.usedEdges D, w i = f i)
      (p : ∀ t ∈ D, S.d₁ f t = 0) (t) (ht : t ∈ D) : S.d₁ w t = 0 := by
    rw [← p t ht,S.by_sides dis,S.by_sides dis]
    exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩)
  obtain ⟨z,h⟩ := u w (fun t ht =>
    (Finset.mem_union.mp ht).elim (closed _ _ l a t) (closed _ _ r b t))
  rw [usedEdges,Finset.union_biUnion] at h
  exact ⟨z,fun i m => (h i (Finset.mem_union_left _ m)).trans (l i m),
    fun i m => (h i (Finset.mem_union_right _ m)).trans (r i m)⟩

theorem exact_left (tri : S.Triangles) (dis : S.Distinct)
    (u : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R)))
    (vanish : ∀ C ⊆ S.usedEdges L ∩ S.usedEdges R, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∀ x, (∀ t ∈ L, S.d₁ x t = 0) → ∑ i ∈ C, x i = 0) :
    S.ExactOn L (S.usedEdges L) := by
  intro x hx
  obtain ⟨z,hz⟩ := S.potential _ x (fun C sub cyc => vanish C sub cyc x hx)
  have zero : S.d₁ (S.d₀ z) = 0 := LinearMap.mem_ker.mp (S.complex tri ⟨z,rfl⟩)
  obtain ⟨y,hy,_⟩ := S.glue_labels dis u hx (fun t _ => congrFun zero t)
    (fun i hi => (hz i hi).symm)
  exact ⟨y,hy⟩

end
end WeakSakuma.Terminal.Skeleton
end
