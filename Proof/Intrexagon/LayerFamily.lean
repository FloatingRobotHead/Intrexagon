module

public import Intrexagon.LayerCover

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Family {ι : Type} (X U : Set Z) (P : Set Z → Prop) (δ : ℝ)
    (K D : ι → Set Z) : Prop where
  comp : ∀ i, IsCompact (K i)
  inside : ∀ i, K i ⊆ D i
  op : ∀ i, IsOpen (D i)
  loc : ∀ i, D i ⊆ U
  dis : Pairwise fun i j => Disjoint (D i) (D j)
  cover : X ∩ U ⊆ ⋃ i, K i
  hold : ∀ i, P (D i)
  small : ∀ i, SmallSet (D i) δ
  tail : ∀ ε > 0, ∀ᶠ i in cofinite, SmallSet (D i) ε

variable {X U : Set Z} {δ : ℝ} {P : Set Z → Prop}

theorem index_small {ι : ℕ → Type} [∀ n, Finite (ι n)] :
    Tendsto (fun i : Σ n, ι n => i.1) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  intro S h
  change {i : Σ n, ι n | i.1 ∈ S}ᶜ.Finite
  have b : Sᶜ.Finite := h
  exact (b.sigma (t := fun _ => univ) (fun _ _ => finite_univ)).subset fun _ x => ⟨x,trivial⟩

theorem nested_parts {ι : Type} [Countable ι] {V : ι → Set Z} {W : ι → Set X}
    (c : IsCompact X) (v : ∀ i, IsOpen (V i)) (w : ∀ i, IsClopen (W i))
    (s : ∀ i, W i ⊆ Subtype.val ⁻¹' V i)
    (d : Pairwise fun i j => Disjoint (W i) (W j)) :
    ∃ D : ι → Set Z,
      (∀ i, IsOpen (D i) ∧ Subtype.val '' W i ⊆ D i ∧ D i ⊆ V i) ∧
      Pairwise fun i j => Disjoint (D i) (D j) := by
  let := isCompact_iff_compactSpace.mp c
  choose A o y using fun i => isOpen_induced_iff.mp (w i).isOpen
  let L (i) := V i ∩ A i
  let K (i) := Subtype.val '' W i
  have a (i) : IsClosed (K i) :=
    ((w i).isClosed.isCompact.image continuous_subtype_val).isClosed
  have b (i) : K i ⊆ L i := by
    rintro _ ⟨x,m,rfl⟩
    exact ⟨s i m,show x ∈ Subtype.val ⁻¹' A i by rwa [y]⟩
  have e (i j) (n : i ≠ j) : Disjoint (K i) (L j) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,m,rfl⟩ k
    exact disjoint_left.mp (d n) m (by rw [← y]; exact k.2)
  obtain ⟨D,z,p⟩ := open_parts a (fun i => (v i).inter (o i)) b e
  exact ⟨D,fun i => ⟨(z i).1,(z i).2.1,fun _ k => ((z i).2.2 (subset_closure k)).1⟩,p⟩

theorem Offers.family (a : Offers X U P) (c : IsCompact X) (q : IsTotallyDisconnected X)
    (o : IsOpen U) (p : 0 < δ) : ∃ ι : Type, Countable ι ∧
      ∃ K D : ι → Set Z, Family X U P δ K D := by
  classical
  let := isCompact_iff_compactSpace.mp c
  let Y := (Subtype.val ⁻¹' U : Set X)
  have y : IsOpen Y := o.preimage continuous_subtype_val
  let _ := y.isLocallyClosed.locallyCompactSpace
  obtain ⟨K,k,e⟩ : IsSigmaCompact Y := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  choose V v m s r useD using fun n (x : Y) =>
    a.choose o (x := x.val.val) ⟨x.val.property,x.property⟩ (lt_min p (Tame.Placed.scale_pos n))
  choose B b h l using fun n (x : Y) => clopen_part c q (v n x) x.val.property (m n x)
  have cover (n) : K n ⊆ ⋃ x, B n x := by
    intro x z
    have u : x ∈ Y := e ▸ mem_iUnion.mpr ⟨n,z⟩
    exact mem_iUnion.mpr ⟨⟨x,u⟩,h _ _⟩
  choose I finite_cover using fun n => (k n).elim_finite_subcover (B n) (fun x => (b n x).isOpen) (cover n)
  let J := Σ n, ↥(I n)
  let L (i : J) := B i.1 i.2.val
  let A (i : J) := V i.1 i.2.val
  obtain ⟨W,w,d,b⟩ := Continuation.disjoint_refinement L (fun i => b _ _)
  have sub (i) : W i ⊆ Subtype.val ⁻¹' A i := (w i).2.trans (l _ _)
  obtain ⟨D,t,z⟩ := nested_parts c (fun i => v _ _) (fun i => (w i).1) sub d
  refine ⟨J,inferInstance,fun i => Subtype.val '' W i,D,
    fun i => (w i).1.isClosed.isCompact.image continuous_subtype_val,
    fun i => (t i).2.1,fun i => (t i).1,
    fun i => (t i).2.2.trans (s _ _),z,?_,
    fun i => useD i.1 i.2.val _ (t i).1 (t i).2.2,?_,?_⟩
  · rintro x ⟨m,y⟩
    have u : (⟨x,m⟩ : X) ∈ Y := y
    rw [← e] at u
    obtain ⟨n,v⟩ := mem_iUnion.mp u
    obtain ⟨i,a,t⟩ := mem_iUnion₂.mp (finite_cover n v)
    obtain ⟨j,l⟩ := mem_iUnion.mp (b (mem_iUnion.mpr ⟨⟨n,⟨i,a⟩⟩,t⟩))
    exact mem_iUnion.mpr ⟨j,⟨_,l,rfl⟩⟩
  · intro i x m y n
    exact (r i.1 i.2.val _ ((t i).2.2 m) _ ((t i).2.2 n)).trans_le (min_le_left _ _)
  intro ε pe
  have low : ∀ᶠ i : J in cofinite, Tame.Placed.scale i.1 < ε :=
    (Tame.Placed.scale_small.comp (index_small (ι := fun n => ↥(I n)))).eventually (gt_mem_nhds pe)
  filter_upwards [low] with i v
  intro x m y n
  exact (r i.1 i.2.val _ ((t i).2.2 m) _ ((t i).2.2 n)).trans
    ((min_le_right _ _).trans_lt v)

end
end Tame.Clear

end
