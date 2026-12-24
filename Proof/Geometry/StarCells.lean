module

public import StarNerve

@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

theorem enlarged_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) (i : Fin n) :
    p ∈ L.enlarged r i ↔ 0 < (r.q p).val (L.v i) ∧ (L.piece B i ∩ L.piece B j).Nonempty := by
  refine ⟨fun hp => ⟨hp.1,hp.2 _ hj⟩,?_⟩
  rintro ⟨pos,h⟩
  obtain ⟨y,_,big⟩ := bw_center small dim (r.q p)
  have mem : y ∈ L.patch j := (big _ (L.piece_sub r j hj).1).le
  rw [← L.piece_target r j] at mem
  obtain ⟨q,hq,eq⟩ := mem
  subst y
  refine ⟨pos,fun k hk => ⟨q,L.mem_piece_of_meet tr r h hq (big _ pos).le,?_⟩⟩
  exact L.mem_piece_of_meet tr r ⟨p,hk,hj⟩ hq (big _ (L.piece_sub r k hk).1).le

open scoped Classical in
def coordinates (r : Projection L.stage B) (p : B.X) : (V → ℝ) × (Fin n → ℝ) :=
  ((r.q p).val,fun i => if p ∈ L.enlarged r i then (r.q p).val (L.v i) else 0)

open scoped Classical in
def linearCopy (B : Stage ↥L.block) (j : Fin n) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) × (Fin n → ℝ) :=
  LinearMap.id.prod (LinearMap.pi fun i =>
    if (L.piece B i ∩ L.piece B j).Nonempty then LinearMap.proj (L.v i) else 0)

theorem linear_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) :
    L.coordinates r p = L.linearCopy B j (r.q p).val := by
  classical
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [coordinates,linearCopy,LinearMap.prod_apply,
    L.enlarged_on_piece tr r small dim hj i]
  by_cases h : (L.piece B i ∩ L.piece B j).Nonempty
  · by_cases pos : 0 < (r.q p).val (L.v i)
    · simp [h,pos]
    have z := le_antisymm (le_of_not_gt pos) (K.nonneg _ (r.q p).property (L.v i))
    simp [h,z]
  simp [h]

theorem coordinates_continuous (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    Continuous (L.coordinates r) := by
  apply (locallyFinite_of_finite (L.piece B)).continuous
  · exact eq_univ_of_forall (fun p => mem_iUnion.mpr (L.piece_cover full p))
  · exact fun j => (L.piece_compact B j).isClosed
  intro j
  exact ((L.linearCopy B j).continuous_of_finiteDimensional.comp
    r.cont.subtype_val).continuousOn.congr fun _ h => L.linear_on_piece tr r small dim h

theorem coordinates_embedding (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    IsClosedEmbedding (L.coordinates r) := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  letI : CompactSpace B.X := full.compact
  apply (L.coordinates_continuous full tr r small dim).isClosedEmbedding
  intro p q eq
  obtain ⟨i,hi⟩ := L.piece_cover full p
  obtain ⟨j,hj⟩ := L.piece_cover full q
  have same : r.q p = r.q q := Subtype.ext (congrArg Prod.fst eq)
  have h : q ∈ L.enlarged r i := by
    by_contra hq
    have eqi := congrFun (congrArg Prod.snd eq) i
    simp only [coordinates,if_pos (L.piece_sub r i hi),if_neg hq] at eqi
    exact (L.piece_sub r i hi).1.ne' eqi
  exact L.coincide_of_meet tr r (h.2 j hj) hi hj same

section Cell
variable (v : V) (a : ℝ) (s : Set V)

def truncated (v : V) (a : ℝ) (s : Set V) : Set (V → ℝ) :=
  {x | (∀ w, 0 ≤ x w) ∧ (∑ w, x w) = 1 ∧ (∀ w ∉ s, x w = 0) ∧ a ≤ x v}

open scoped Classical in
def corner (v : V) (a : ℝ) (w u : V) : ℝ :=
  (if u = v then a else 0) + (if u = w then 1-a else 0)

theorem convex_truncated : Convex ℝ (truncated v a s) := by
  rintro x ⟨xn,xt,xs,xv⟩ y ⟨yn,yt,ys,yv⟩ b c hb hc hbc
  refine ⟨fun w => add_nonneg (mul_nonneg hb (xn w)) (mul_nonneg hc (yn w)),?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      xt,yt,mul_one,hbc]
  · intro w hw
    simp [xs w hw,ys w hw]
  have le := add_le_add (mul_le_mul_of_nonneg_left xv hb) (mul_le_mul_of_nonneg_left yv hc)
  rw [← add_mul,hbc,one_mul] at le
  exact le

theorem corner_mem (ha : 0 ≤ a) (hl : a < 1) (hv : v ∈ s) {w : V} (hw : w ∈ s) :
    corner v a w ∈ truncated v a s := by
  classical
  refine ⟨fun u => ?_,?_,fun u hu => ?_,?_⟩
  · exact add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg (sub_nonneg.mpr hl.le) le_rfl)
  · simp only [corner,Finset.sum_add_distrib]
    simp
  · have n : u ≠ v := fun h => hu (h.symm ▸ hv)
    have m : u ≠ w := fun h => hu (h.symm ▸ hw)
    simp [corner,n,m]
  simp only [corner,if_true]
  exact le_add_of_nonneg_right (ite_nonneg (sub_nonneg.mpr hl.le) le_rfl)

theorem truncated_hull (ha : 0 ≤ a) (hl : a < 1) (hv : v ∈ s) :
    truncated v a s = convexHull ℝ (corner v a '' s) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min (image_subset_iff.mpr
    fun _ hw => corner_mem v a s ha hl hv hw) (convex_truncated v a s))
  rintro x ⟨xn,xt,xs,xv⟩
  let b (u : V) := if u = v then a else 0
  let t (u : V) := (x u - b u) * (1-a)⁻¹
  have hpos : 0 < 1-a := sub_pos.mpr hl
  have nonneg (u : V) (_ : u ∈ s.toFinset) : 0 ≤ t u := by
    apply mul_nonneg _ (inv_nonneg.mpr hpos.le)
    unfold b
    split
    · subst u
      exact sub_nonneg.mpr xv
    exact sub_nonneg.mpr (xn _)
  have mass : ∑ u ∈ s.toFinset, x u = 1 :=
    (Finset.sum_subset (Finset.subset_univ _)
      (fun u _ h => xs u (by simpa using h))).trans xt
  have total : ∑ u ∈ s.toFinset, t u = 1 := by
    simp only [t,← Finset.sum_mul,Finset.sum_sub_distrib,mass]
    have sb : ∑ u ∈ s.toFinset, b u = a := by simp [b,hv]
    rw [sb,mul_inv_cancel₀ hpos.ne']
  have bary : ∑ u ∈ s.toFinset, t u • corner v a u = x := by
    funext w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,corner,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,total,one_mul]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq]
    by_cases h : w ∈ s
    · rw [if_pos (Set.mem_toFinset.mpr h)]
      change b w + (x w - b w) * (1 - a)⁻¹ * (1-a) = x w
      rw [mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one,add_sub_cancel]
    have n : w ≠ v := fun e => h (e.symm ▸ hv)
    simp [n,h,xs w h]
  rw [← bary]
  exact (convex_convexHull ℝ _).sum_mem nonneg total fun u hu =>
    subset_convexHull ℝ _ ⟨u,Set.mem_toFinset.mp hu,rfl⟩

end Cell

end
end WeakSakuma.StarGraph
end
