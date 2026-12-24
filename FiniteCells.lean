module
public import Statement

@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

structure AffineTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : E →ₗ[ℝ] ℝ
  c : ℝ

namespace AffineTest
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def eval (p : AffineTest E) (x : E) : ℝ := p.L x - p.c

theorem eval_cont [FiniteDimensional ℝ E] (p : AffineTest E) : Continuous p.eval :=
  p.L.continuous_of_finiteDimensional.sub continuous_const

theorem eval_mix (p : AffineTest E) (x y : E) {a b : ℝ} (h : a+b = 1) :
    p.eval (a • x + b • y) = a * p.eval x + b * p.eval y := by
  rw [eval,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval,eval]
  rw [show b = 1 - a by linarith]
  ring

theorem weak_near [FiniteDimensional ℝ E] {J : Type} [Finite J]
    (test : J → AffineTest E) (x : E) :
    ∀ᶠ z in 𝓝 x, ∀ j, (0 ≤ (test j).eval z → 0 ≤ (test j).eval x) ∧
      ((test j).eval z ≤ 0 → (test j).eval x ≤ 0) := by
  apply eventually_all.mpr
  intro j
  have c := (test j).eval_cont.continuousAt (x := x)
  rcases lt_trichotomy ((test j).eval x) 0 with h|h|h
  · exact (c.eventually (gt_mem_nhds h)).mono fun _ g =>
      ⟨fun ge => (g.not_ge ge).elim,fun _ => h.le⟩
  · exact Eventually.of_forall fun _ => ⟨fun _ => h.ge,fun _ => h.le⟩
  exact (c.eventually (lt_mem_nhds h)).mono fun _ g =>
    ⟨fun _ => h.le,fun le => (g.not_ge le).elim⟩

end AffineTest

structure FiniteCells (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : Type) [Fintype J] where
  test : J → AffineTest E
  region : Set E
  compact : IsCompact region
  saturated : ∀ x ∈ region, ∀ y : E,
    (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
    (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ region

namespace FiniteCells
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [Fintype J] (A : FiniteCells E J)

def label (x : E) : Set (J × Bool) :=
  {p | if p.2 then 0 ≤ (A.test p.1).eval x else (A.test p.1).eval x ≤ 0}

theorem sub_iff {x y : E} : A.label x ⊆ A.label y ↔
    (∀ i, 0 ≤ (A.test i).eval x → 0 ≤ (A.test i).eval y) ∧
    (∀ i, (A.test i).eval x ≤ 0 → (A.test i).eval y ≤ 0) := by
  constructor
  · exact fun h => ⟨fun i => @h (i,true),fun i => @h (i,false)⟩
  rintro ⟨pos,neg⟩ ⟨i,_|_⟩
  · exact neg i
  exact pos i

abbrev V := ↥(A.label '' A.region)

def center (i : A.V) := i.property.choose

theorem center_mem (i : A.V) : A.center i ∈ A.region := i.property.choose_spec.1
@[simp] theorem center_label (i : A.V) : A.label (A.center i) = i.val := i.property.choose_spec.2

theorem face_mem {i : A.V} {y : E} (h : i.val ⊆ A.label y) : y ∈ A.region := by
  rw [← A.center_label i] at h
  exact A.saturated _ (A.center_mem i) y ((A.sub_iff).mp h).1 ((A.sub_iff).mp h).2

noncomputable instance vertices : Fintype A.V := by
  classical
  exact Fintype.ofFinite _

def Coords (u : A.V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
    ∀ i j, u i ≠ 0 → u j ≠ 0 → i.val ⊆ j.val ∨ j.val ⊆ i.val

def K : Tower.Complex A.V where
  points := {u | A.Coords u}
  nonneg _ h := h.1
  total _ h := h.2.1
  face _ h _ n t f := ⟨n,t,fun i j a b => h.2.2 i j (mt (f i) a) (mt (f j) b)⟩

open scoped Classical in
theorem vertex_coords (i : A.V) : A.Coords (Tower.Complex.vertex i) := by
  refine ⟨Tower.Complex.vertex_nonneg _,Tower.Complex.vertex_mass _,?_⟩
  intro j k hj hk
  have nz (a) (h : Tower.Complex.vertex i a ≠ 0) : a = i := by_contra (fun ne => h (ite_eq_right ne))
  rw [nz j hj,nz k hk]
  exact Or.inl Subset.rfl

def point (u : A.V → ℝ) : E := ∑ i, u i • A.center i

theorem eval_point {u : A.V → ℝ} (h : A.Coords u) (p : AffineTest E) :
    p.eval (A.point u) = ∑ i, u i * p.eval (A.center i) := by
  simp only [point,AffineTest.eval,map_sum,map_smul,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,h.2.1,one_mul]

theorem first_coord {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  let S := {i : A.V | u i ≠ 0}
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.2.1.trans_ne one_ne_zero)
  have ne : S.Nonempty := ⟨j,hj⟩
  obtain ⟨i,hi,minimal⟩ := Set.Finite.exists_minimalFor (fun i : A.V => i.val) S
    (Set.toFinite S) ne
  exact ⟨i,hi,fun j hj => (h.2.2 i j hi hj).elim id (minimal hj)⟩

theorem point_label {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ A.label (A.point u) = i.val ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  obtain ⟨i,hi,first⟩ := A.first_coord h
  have pos : 0 < u i := lt_of_le_of_ne (h.1 i) hi.symm
  have le (j) (hj : u j ≠ 0) : A.label (A.center i) ⊆ A.label (A.center j) := by
    simpa only [A.center_label] using first j hj
  have up (p) (hp : 0 ≤ (A.test p).eval (A.center i)) (j) :
      0 ≤ u j * (A.test p).eval (A.center j) := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonneg (h.1 j) (((A.sub_iff).mp (le j hj)).1 p hp)
  have down (p) (hp : (A.test p).eval (A.center i) ≤ 0) (j) :
      u j * (A.test p).eval (A.center j) ≤ 0 := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonpos_of_nonneg_of_nonpos (h.1 j) (((A.sub_iff).mp (le j hj)).2 p hp)
  refine ⟨i,hi,?_,first⟩
  rw [← A.center_label i]
  apply Set.Subset.antisymm
  · apply A.sub_iff.mpr
    constructor
    · intro p hp
      by_contra! bad
      rw [A.eval_point h] at hp
      exact (Finset.sum_neg' (s := Finset.univ) (fun j _ => down p bad.le j)
        ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg pos bad⟩).not_ge hp
    intro p hp
    by_contra! bad
    rw [A.eval_point h] at hp
    exact (Finset.sum_pos' (s := Finset.univ) (fun j _ => up p bad.le j)
      ⟨i,Finset.mem_univ _,mul_pos pos bad⟩).not_ge hp
  apply A.sub_iff.mpr
  constructor
  · intro p hp
    rw [A.eval_point h]
    exact Finset.sum_nonneg fun j _ => up p hp j
  intro p hp
  rw [A.eval_point h]
  exact Finset.sum_nonpos fun j _ => down p hp j

theorem point_in_region {u : A.V → ℝ} (h : A.Coords u) : A.point u ∈ A.region := by
  obtain ⟨i,_,m,_⟩ := A.point_label h
  exact A.face_mem (i := i) m.symm.subset

theorem point_continuous : Continuous A.point :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem inj : Set.InjOn A.point A.K.points := by
  let e : ↥A.K.points → E := A.point ∘ Subtype.val
  have dis (z : ↥A.K.points × ↥A.K.points) (hz : z ∈ Position.separated A.K) :
      e z.1 ≠ e z.2 := by
    intro eq
    obtain ⟨i,hi,il,_⟩ := A.point_label (u := z.1.val) z.1.property
    obtain ⟨j,hj,jl,_⟩ := A.point_label (u := z.2.val) z.2.property
    have ij : i = j := Subtype.ext (il.symm.trans ((congrArg A.label eq).trans jl))
    subst j
    exact (hz i).elim hi hj
  have inj : Injective e := Position.injective_of_separated (q := id)
    injective_id.IsLocallyInjective (A.point_continuous.comp continuous_subtype_val)
    (p := A.center) (fun _ => rfl) dis
  exact fun x hx y hy eq => congrArg Subtype.val (inj (show e ⟨x,hx⟩ = e ⟨y,hy⟩ from eq))

theorem labels_near (x : E) : ∀ᶠ z in 𝓝 x, A.label z ⊆ A.label x :=
  (AffineTest.weak_near A.test x).mono fun _ h =>
    A.sub_iff.mpr ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem closed_constraints (I : Set (J × Bool)) :
    IsClosed {x | I ⊆ A.label x} :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (A.labels_near x).mono fun _ h g => hx (g.trans h))

theorem reverse_of_active {x y : E} (h : A.label x ⊆ A.label y)
    (same : ∀ k, (A.test k).eval y = 0 → (A.test k).eval x = 0) :
    A.label y ⊆ A.label x := by
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  apply A.sub_iff.mpr
  constructor
  · intro k hk
    by_contra! lt
    exact lt.ne (same k ((neg k lt.le).antisymm hk))
  intro k hk
  by_contra! lt
  exact lt.ne' (same k (hk.antisymm (pos k lt.le)))

open AffineMap

theorem compact_ray {x c : E} (hx : x ∈ A.region) (ne : x ≠ c) :
    IsCompact {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (lineMap c x t)} := by
  have comp := A.compact.of_isClosed_subset (A.closed_constraints (A.label x))
    fun y h => A.saturated _ hx y (A.sub_iff.mp h).1 (A.sub_iff.mp h).2
  have emb : IsClosedEmbedding (lineMap c x : ℝ →ᵃ[ℝ] E) := by
    simp_rw [show ⇑(lineMap c x : ℝ →ᵃ[ℝ] E) = fun t => t • (x-c) + c from
      funext fun _ => lineMap_apply_module' _ _ _]
    exact (Homeomorph.addRight c).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (𝕜 := ℝ) (sub_ne_zero.mpr ne))
  exact (emb.isCompact_preimage comp).inter_left isClosed_Ici

theorem signs_near {α : Type*} [TopologicalSpace α] {a : α} {g : α → E}
    (c : Continuous g) (zero : ∀ j, (A.test j).eval (g a) = 0 → ∀ y, (A.test j).eval (g y) = 0) :
    ∀ᶠ y in 𝓝 a, A.label (g a) ⊆ A.label (g y) := by
  exact (c.continuousAt.eventually (A.labels_near (g a))).mono fun y h =>
    A.reverse_of_active h (fun j e => zero j e y)

theorem larger_label {x c : E} (hx : x ∈ A.region) (ne : x ≠ c)
    (hc : A.label x = A.label c) :
    ∃ y ∈ A.region, A.label x ⊂ A.label y ∧
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (1-a) • c + a • y = x := by
  have one : (1:ℝ) ∈ {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (lineMap c x t)} := by
    simp
  obtain ⟨t,⟨ht,h⟩,largest⟩ := (A.compact_ray hx ne).exists_isGreatest ⟨1,one⟩
  have sub := A.sub_iff.mp h
  refine ⟨_,A.saturated _ hx _ sub.1 sub.2,ssubset_iff_subset_ne.mpr ⟨h,?_⟩,?_⟩
  · intro same
    have near : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have keeps : ∀ᶠ s : ℝ in 𝓝 t, A.label x ⊆ A.label (lineMap c x s) := by
      nth_rw 1 [same]
      apply A.signs_near (g := lineMap c x) lineMap_continuous
      intro j e s
      obtain ⟨pos,neg⟩ := A.sub_iff.mp same.symm.subset
      have zx := (neg j e.le).antisymm (pos j e.ge)
      obtain ⟨pos,neg⟩ := A.sub_iff.mp hc.subset
      have zc := (neg j zx.le).antisymm (pos j zx.ge)
      rw [lineMap_apply_module,AffineTest.eval_mix _ _ _ (sub_add_cancel _ _),zc,zx]
      simp
    obtain ⟨s,ts,hs⟩ := (near.and (keeps.filter_mono nhdsWithin_le_nhds)).exists
    exact ts.not_ge (largest (show s ∈ _ from ⟨ht.trans ts.le,hs⟩))
  have pos := zero_lt_one.trans_le ht
  refine ⟨t⁻¹,inv_pos.mpr pos,inv_le_one_of_one_le₀ ht,?_⟩
  rw [← lineMap_apply_module,lineMap_lineMap_right,inv_mul_cancel₀ pos.ne',lineMap_apply_one]

theorem join_center (i : A.V) {u : A.V → ℝ} (hu : A.Coords u)
    (sub : ∀ j, u j ≠ 0 → i.val ⊆ j.val)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ v : A.V → ℝ, A.Coords v ∧ A.point v = (1-a) • A.center i + a • A.point u ∧
      ∀ j, v j ≠ 0 → i.val ⊆ j.val := by
  classical
  let v : A.V → ℝ := fun j => (if j = i then 1-a else 0) + a*u j
  have nz (j) (hv : v j ≠ 0) : j = i ∨ u j ≠ 0 := by
    by_cases he : j = i
    · exact Or.inl he
    exact Or.inr (fun h => hv (by simp [v,he,h]))
  have vs (j) (h : v j ≠ 0) : i.val ⊆ j.val := by
    rcases nz _ h with rfl|e
    · exact Subset.rfl
    exact sub _ e
  refine ⟨v,⟨fun j => ?_,?_,?_⟩,?_,vs⟩
  · refine add_nonneg ?_ (mul_nonneg ha (hu.1 j))
    split
    · exact sub_nonneg.mpr ha'
    exact le_rfl
  · simp only [v,Finset.sum_add_distrib,Fintype.sum_ite_eq',← Finset.mul_sum,hu.2.1,
      mul_one,sub_add_cancel]
  · intro j k hj hk
    rcases nz _ hj with rfl|h
    · exact .inl (vs _ hk)
    rcases nz _ hk with rfl|e
    · exact .inr (vs _ hj)
    exact hu.2.2 j k h e
  simp only [point,v,add_smul,mul_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Finset.smul_sum]

theorem surj (x : E) (hx : x ∈ A.region) :
    ∃ u : A.V → ℝ, A.Coords u ∧ A.point u = x ∧ ∀ j, u j ≠ 0 → A.label x ⊆ j.val := by
  classical
  generalize eq : A.label x = n
  induction n using WellFoundedGT.induction generalizing x with
  | _ n ih =>
    subst n
    let i : A.V := ⟨A.label x,x,hx,rfl⟩
    by_cases e : x = A.center i
    · refine ⟨_,A.vertex_coords i,?_,?_⟩
      · simpa only [point,Tower.Complex.vertex,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq']
          using e.symm
      intro j hj
      rw [show j = i from by_contra (fun he => hj (ite_eq_right he))]
    have hc : A.label x = A.label (A.center i) := (A.center_label i).symm
    obtain ⟨y,hy,hlt,a,ha,ha',mix⟩ := A.larger_label hx e hc
    obtain ⟨u,hu,p,s⟩ := ih _ hlt y hy rfl
    obtain ⟨v,hv,g,t⟩ := A.join_center i hu
      (fun j h => hlt.1.trans (s j h)) ha.le ha'
    rw [p,mix] at g
    exact ⟨v,hv,g,t⟩

def tangent (i : A.V) : Submodule ℝ E :=
  ⨅ k : {k : J // (A.test k).eval (A.center i) = 0}, (A.test k.val).L.ker

theorem mem_tangent {i : A.V} {x : E} :
    x ∈ A.tangent i ↔ ∀ k, (A.test k).eval (A.center i) = 0 → (A.test k).L x = 0 := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

theorem active_mono {i j : A.V} (h : i.val ⊆ j.val) (k : J)
    (e : (A.test k).eval (A.center i) = 0) : (A.test k).eval (A.center j) = 0 := by
  rw [← A.center_label i,← A.center_label j] at h
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  exact (neg k e.le).antisymm (pos k e.ge)

theorem tangent_le {i j : A.V} (h : i.val ⊆ j.val) : A.tangent j ≤ A.tangent i :=
  fun _ hv => A.mem_tangent.mpr fun k e => A.mem_tangent.mp hv k (A.active_mono h k e)

theorem center_sub_mem {i j : A.V} (h : i.val ⊆ j.val) :
    A.center i - A.center j ∈ A.tangent i := by
  apply A.mem_tangent.mpr
  intro k e
  rw [map_sub,sub_eq_zero]
  exact (sub_eq_zero.mp e).trans (sub_eq_zero.mp (A.active_mono h k e)).symm

theorem tangent_lt {i j : A.V} (h : i.val ⊂ j.val) : A.tangent j < A.tangent i := by
  refine lt_of_le_not_ge (A.tangent_le h.1) fun bad => ?_
  apply h.2
  rw [← A.center_label j,← A.center_label i]
  apply A.reverse_of_active (by rw [A.center_label,A.center_label]; exact h.1)
  intro k ej
  have e := A.mem_tangent.mp (bad (A.center_sub_mem h.1)) k ej
  rw [map_sub,sub_eq_zero] at e
  exact sub_eq_zero.mpr (e.trans (sub_eq_zero.mp ej))

def rank (i : A.V) := Module.finrank ℝ (A.tangent i)

theorem rank_drop {i j : A.V} (h : i.val ⊂ j.val) : A.rank j < A.rank i :=
  Submodule.finrank_lt_finrank_of_lt (A.tangent_lt h)

theorem rank_inj {i j : A.V} (h : i.val ⊆ j.val ∨ j.val ⊆ i.val)
    (e : A.rank i = A.rank j) : i = j := by
  by_contra ne
  have nv : i.val ≠ j.val := fun v => ne (Subtype.ext v)
  rcases h with l|r
  · exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨l,nv⟩)).ne e.symm
  exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨r,nv.symm⟩)).ne e

def realize : ↥A.K.points → E := A.point ∘ Subtype.val

theorem realize_embedding : IsEmbedding A.realize := by
  let : CompactSpace ↥A.K.points := isCompact_iff_compactSpace.mp A.K.compact
  have c : Continuous A.realize := A.point_continuous.comp continuous_subtype_val
  exact (c.isClosedEmbedding (fun x y h => Subtype.ext (A.inj x.property y.property h))).isEmbedding

theorem realize_range : range A.realize = A.region := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact A.point_in_region x.property
  intro y hy
  obtain ⟨p,hp,eq,_⟩ := A.surj y hy
  exact ⟨⟨p,hp⟩,eq⟩

end FiniteCells
end
end WeakSakuma
end
