module

public import Winding
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
noncomputable section

variable {X : Type*} [TopologicalSpace X]

namespace BoundaryPush

variable [T2Space X]

theorem extend_box {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {j : D → X} (ej : IsEmbedding j)
    {r : D → D} (cr : Continuous r) (ir : Injective r)
    (front : ∀ p, j p ∉ interior (range j) → r p = p) :
    ∃ g : X → X, IsClosedEmbedding g ∧ (∀ p, g (j p) = j (r p)) ∧
      ∀ x, x ∉ interior (range j) → g x = x := by
  let g : X → X := extend j (j ∘ r) id
  have inBox (p) : g (j p) = j (r p) := ej.injective.extend_apply _ _ p
  have out (x) (h : x ∉ interior (range j)) : g x = x := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox,front p h]
    exact extend_apply' (f := j) (j ∘ r) id x a
  have closedBox := (isCompact_range ej.continuous).isClosed
  have outside : EqOn g id (interior (range j))ᶜ := fun x hx => out x hx
  have onBox : ContinuousOn g (range j) := by
    rw [← image_univ,ej.isInducing.continuousOn_image_iff,show g ∘ j = j ∘ r from funext inBox]
    exact (ej.continuous.comp cr).continuousOn
  have cg : Continuous g := by
    have off := continuous_id.continuousOn.congr outside
    have union : range j ∪ (interior (range j))ᶜ = univ :=
      Set.eq_univ_of_forall fun x => (em (x ∈ interior (range j))).imp_left (fun h => interior_subset h)
    rw [← continuousOn_univ,← union]
    exact onBox.union_of_isClosed off closedBox isOpen_interior.isClosed_compl
  have mem (x) : g x ∈ range j ↔ x ∈ range j := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox]
      exact iff_of_true (mem_range_self _) (mem_range_self _)
    rw [out _ (fun h => a (interior_subset h))]
  have inj : Injective g := by
    intro x y e
    have iff : x ∈ range j ↔ y ∈ range j := by rw [← mem,← mem y,e]
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      obtain ⟨q,rfl⟩ := iff.mp (mem_range_self p)
      rw [inBox,inBox] at e
      exact congrArg j (ir (ej.injective e))
    rw [out x (fun h => a (interior_subset h)),
      out y (fun h => a (iff.mpr (interior_subset h)))] at e
    exact e
  have closed : IsClosedMap g := by
    intro A ca
    have split : A = (A ∩ range j) ∪ (A \ interior (range j)) := by
      ext x
      simp only [mem_union,mem_inter_iff,mem_sdiff]
      have : x ∈ interior (range j) → x ∈ range j := fun h => interior_subset h
      tauto
    have fixed : EqOn g id (A \ interior (range j)) := fun _ h => outside h.2
    rw [split,image_union,fixed.image_eq_self]
    exact (((isCompact_range ej.continuous).of_isClosed_subset
      (ca.inter closedBox) inter_subset_right).image cg).isClosed.union (ca.sdiff isOpen_interior)
  exact ⟨g,.of_continuous_injective_isClosedMap cg inj closed,inBox,out⟩

end BoundaryPush

variable [T2Space X] {B C : Set X}

abbrev HalfSpace3 := ↥({y : (ℝ × ℝ) × ℝ | 0 ≤ y.2} : Set ((ℝ × ℝ) × ℝ))

def BoundaryChartAt (B : Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X HalfSpace3, x ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ B ↔ (e y).val.2 = 0

def HasBoundaryCharts (B : Set X) : Prop :=
  ∀ x ∈ B, BoundaryChartAt B x

section Frontier

omit [T2Space X]

abbrev HalfSpace2 := ↥({p : ℝ × ℝ | 0 ≤ p.2} : Set (ℝ × ℝ))
abbrev Quadrant3 := ↥({p : HalfSpace2 × ℝ | 0 ≤ p.2} : Set (HalfSpace2 × ℝ))

def flattenCorner : Quadrant3 ≃ₜ HalfSpace3 where
  toFun p := ⟨((p.val.1.val.1,p.val.1.val.2 - p.val.2),min p.val.1.val.2 p.val.2),
    le_min (show 0 ≤ p.val.1.val.2 from p.val.1.property) (show 0 ≤ p.val.2 from p.property)⟩
  invFun p := ⟨(⟨(p.val.1.1,p.val.2 + max p.val.1.2 0),
    add_nonneg (show 0 ≤ p.val.2 from p.property) (le_max_right _ _)⟩,p.val.2 + max (-p.val.1.2) 0),
      add_nonneg (show 0 ≤ p.val.2 from p.property) (le_max_right _ _)⟩
  left_inv := by
    rintro ⟨⟨⟨⟨x,y⟩,hy⟩,z⟩,hz⟩
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_)
    · change min y z + max (y-z) 0 = y
      rcases le_total y z with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
      rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
    change min y z + max (-(y-z)) 0 = z
    rw [neg_sub]
    rcases le_total y z with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
    rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
  right_inv := by
    rintro ⟨⟨⟨x,d⟩,t⟩,ht⟩
    refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) ?_)
    · change t + max d 0 - (t + max (-d) 0) = d
      rcases le_total d 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
      rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    change min (t + max d 0) (t + max (-d) 0) = t
    rcases le_total d 0 with h|h
    · rw [max_eq_right h,add_zero,min_eq_left (le_add_of_nonneg_right (le_max_right _ _))]
    rw [max_eq_right (neg_nonpos.mpr h),add_zero,
      min_eq_right (le_add_of_nonneg_right (le_max_right _ _))]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    fun_prop

theorem flattenCorner_boundary (p : Quadrant3) :
    (flattenCorner p).val.2 = 0 ↔ p.val.1.val.2 = 0 ∨ p.val.2 = 0 := by
  change min p.val.1.val.2 p.val.2 = 0 ↔ _
  constructor
  · rcases le_total p.val.1.val.2 p.val.2 with h|h
    · rw [min_eq_left h]; exact Or.inl
    rw [min_eq_right h]; exact Or.inr
  intro h
  exact le_antisymm (h.elim (fun k => (min_le_left _ _).trans_eq k)
    (fun k => (min_le_right _ _).trans_eq k)) (le_min (show 0 ≤ p.val.1.val.2 from p.val.1.property) (show 0 ≤ p.val.2 from p.property))

variable {Y : Type*} [TopologicalSpace Y] {D : Set Y} {x : X}

theorem BoundaryChartAt.pullback {e : OpenPartialHomeomorph X Y} (src : x ∈ e.source)
    (base : ∀ p ∈ e.source, p ∈ B ↔ e p ∈ D) (h : BoundaryChartAt D (e x)) :
    BoundaryChartAt B x := by
  obtain ⟨c,hc,eq⟩ := h
  exact ⟨e.trans c,⟨src,hc⟩,fun p hp => (base _ hp.1).trans (eq _ hp.2)⟩

theorem chart_on_open {U : Set X} (op : IsOpen U) (hx : x ∈ U) {g : ↥U → Y}
    (og : IsOpenEmbedding g) :
    ∃ f : OpenPartialHomeomorph X Y, x ∈ f.source ∧
      ∀ p ∈ f.source, ∃ hu : p ∈ U, f p = g ⟨p,hu⟩ := by
  let : Nonempty ↥U := ⟨⟨x,hx⟩⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  refine ⟨i.symm.trans (og.toOpenPartialHomeomorph g),
    ⟨i.map_source (show (⟨x,hx⟩ : U) ∈ i.source from mem_univ _),mem_univ _⟩,?_⟩
  intro p hp
  have eq : (i.symm p).val = p := i.right_inv hp.1
  exact ⟨eq ▸ (i.symm p).property,congrArg g (Subtype.ext eq)⟩

theorem BoundaryChartAt.of_subspace {A U : Set X} (op : IsOpen U) (u : x ∈ U)
    (sub : U ⊆ A) (e : ↥A ≃ₜ Y) (base : ∀ p : ↥A, p.val ∈ U → (p.val ∈ B ↔ e p ∈ D))
    (h : BoundaryChartAt D (e ⟨x,sub u⟩)) : BoundaryChartAt B x := by
  have openIncl : IsOpenEmbedding (inclusion sub) :=
    .inclusion sub (op.preimage continuous_subtype_val)
  obtain ⟨f,src,act⟩ := chart_on_open op u (e.isOpenEmbedding.comp openIncl)
  refine BoundaryChartAt.pullback (D := D) src ?_ ?_
  · intro p hp
    obtain ⟨hu,eq⟩ := act p hp
    rw [eq]
    exact base ⟨p,sub hu⟩ hu
  rw [(act x src).choose_spec]
  exact h

theorem restrict_chart {S : Set X} {T : Set Y} {z : ↥S}
    (e : OpenPartialHomeomorph X Y) (hz : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ S ↔ e p ∈ T) :
    ∃ f : OpenPartialHomeomorph ↥S ↥T, z ∈ f.source ∧
      ∀ p ∈ f.source, p.val ∈ e.source ∧ (f p).val = e p.val := by
  classical
  let t : ↥T := ⟨e z.val,(cut _ hz).mp z.property⟩
  let u : ↥S → ↥T := fun p => if h : e p.val ∈ T then ⟨e p.val,h⟩ else t
  let v : ↥T → ↥S := fun q => if h : e.symm q.val ∈ S then ⟨e.symm q.val,h⟩ else z
  have ueq (p : ↥S) (h : p.val ∈ e.source) : (u p).val = e p.val := by
    simp only [u,dif_pos ((cut p.val h).mp p.property)]
  have veq (q : ↥T) (h : q.val ∈ e.target) : (v q).val = e.symm q.val := by
    have m : e.symm q.val ∈ S := (cut _ (e.map_target h)).mpr (by rw [e.right_inv h]; exact q.property)
    simp only [v,dif_pos m]
  have us : MapsTo u ((Subtype.val : S → X) ⁻¹' e.source) ((Subtype.val : T → Y) ⁻¹' e.target) := by
    intro p hp
    change (u p).val ∈ e.target
    rw [ueq _ hp]
    exact e.map_source hp
  have vt : MapsTo v ((Subtype.val : T → Y) ⁻¹' e.target) ((Subtype.val : S → X) ⁻¹' e.source) := by
    intro q hq
    change (v q).val ∈ e.source
    rw [veq _ hq]
    exact e.map_target hq
  let f : OpenPartialHomeomorph ↥S ↥T := {
    toFun := u
    invFun := v
    source := (Subtype.val : S → X) ⁻¹' e.source
    target := (Subtype.val : T → Y) ⁻¹' e.target
    map_source' := us
    map_target' := vt
    left_inv' := by
      intro p h
      apply Subtype.ext
      rw [veq _ (us h),ueq _ h,e.left_inv h]
    right_inv' := by
      intro q h
      apply Subtype.ext
      rw [ueq _ (vt h),veq _ h,e.right_inv h]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun p h => ueq p h)
    continuousOn_invFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun q h => veq q h) }
  exact ⟨f,hz,fun p h => ⟨h,ueq p h⟩⟩

def SectionChart (D : Set Y) (y : Y) : Prop :=
  (∃ c : OpenPartialHomeomorph Y (ℝ × ℝ), y ∈ c.source ∧ Disjoint c.source D) ∨
  (∃ c : OpenPartialHomeomorph Y HalfSpace2, y ∈ c.source ∧
    ∀ p ∈ c.source, p ∈ D ↔ (c p).val.2 = 0)

theorem BoundaryChartAt.of_product {S : Set X} {F : Set ↥S} {z : ↥S}
    (e : OpenPartialHomeomorph X (Y × ℝ)) (hz : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ S ↔ 0 ≤ (e p).2)
    (base : ∀ p : ↥S, p.val ∈ e.source → (p ∈ F ↔ (e p.val).1 ∈ D ∨ (e p.val).2 = 0))
    (h : SectionChart D (e z.val).1) : BoundaryChartAt F z := by
  rcases h with ⟨c,hc,disj⟩|⟨c,hc,old⟩
  · let g := e.trans (c.prod (OpenPartialHomeomorph.refl ℝ))
    have mem : z.val ∈ g.source := ⟨hz,hc,mem_univ _⟩
    obtain ⟨f,hf,fval⟩ := restrict_chart (z := z) (T := {p : (ℝ × ℝ) × ℝ | 0 ≤ p.2})
      g mem (fun p hp => cut p hp.1)
    refine ⟨f,hf,?_⟩
    intro p hp
    obtain ⟨m,v⟩ := fval p hp
    rw [base p m.1,v]
    exact or_iff_right (disjoint_left.mp disj m.2.1)
  let g := e.trans (c.prod (OpenPartialHomeomorph.refl ℝ))
  have mem : z.val ∈ g.source := ⟨hz,hc,mem_univ _⟩
  obtain ⟨f,hf,fval⟩ := restrict_chart (z := z) (T := {p : HalfSpace2 × ℝ | 0 ≤ p.2})
    g mem (fun p hp => cut p hp.1)
  refine ⟨f.trans flattenCorner.toOpenPartialHomeomorph,⟨hf,mem_univ _⟩,?_⟩
  intro p hp
  obtain ⟨m,v⟩ := fval p hp.1
  change p ∈ F ↔ (flattenCorner (f p)).val.2 = 0
  rw [base p m.1,old (e p.val).1 m.2.1,flattenCorner_boundary,v]
  rfl

end Frontier
end
end WeakSakuma
end
