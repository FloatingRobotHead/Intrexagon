module
public import PeakClear
public import VertexDisk
public import VertexRay
public import PeakModel
public import FlatTerminal

@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

namespace Triangulation
open HalfSquare
variable (D : H.Triangulation)

theorem clear_vertex (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (avoid : Disjoint (D.star v) (range H.curve)) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) (D.star v) := by
  obtain ⟨b,eb,rb,rim,form⟩ := D.vertex_disk cf charts v bd hv

  let g : C(Box × I,H.B.X) := ⟨fun p => D.starRay v (b p.1).val (b p.1).property.1 p.2,
    (D.starRay_prod v).comp ((eb.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let r : C(Box × I,Peak) := ⟨fun p => conePoint p.1 p.2,cone_quotient.continuous⟩
  have q : IsQuotientMap r := cone_quotient
  have fact : FactorsThrough g r := by
    rintro ⟨x,t⟩ ⟨y,s⟩ eq
    obtain ⟨rfl,h⟩ := (cone_eq x y t s).mp eq
    by_cases ht : t = 0
    · simp [g,ht]
    rw [h ht]
  let j := q.lift g fact
  have eq (x t) : j (conePoint x t) = D.starRay v (b x).val (b x).property.1 t :=
    DFunLike.congr_fun (q.lift_comp g fact) (x,t)
  have ij : Injective j := by
    intro p q h
    obtain ⟨x,t,rfl⟩ := cone_surj p
    obtain ⟨y,s,rfl⟩ := cone_surj q
    rw [eq,eq] at h
    obtain ⟨ts,hxy⟩ := D.starRay_inj v (b x) (b y) t s h
    exact (cone_eq x y t s).mpr ⟨ts,fun nz => eb.injective (hxy nz)⟩
  have star (p : Peak) : j p ∈ D.star v ↔ p.val.1 < 1 := by
    obtain ⟨x,t,rfl⟩ := cone_surj p
    rw [eq,D.starRay_in_star]
    rfl
  have mem (p : Peak) : j p ∈ D.closedStar v := by
    rcases p.property.2.eq_or_lt with h|h
    · obtain ⟨x,t,rfl⟩ := cone_surj p
      rw [eq,show t = 1 from Subtype.ext h,D.starRay_one]
      exact (b x).property.1
    exact ⟨_,(star p).mpr h,fun _ h => h⟩
  have fj : Finite3 ((P.e ∘ H.r.q) ∘ j) := by
    apply cone_form (P.e (H.r.q (D.starTip v))) _ form
    intro x t
    simp only [comp_apply,eq,linkProjection]
    exact D.starRay_projection _ _ _ _
  have side (p : Peak) (lt : ‖p.val.2‖ < p.val.1) : j p ∉ H.interiorSetᶜ := by
    intro boundary
    obtain ⟨x,t,rfl⟩ := cone_surj p
    change ‖t.val • x.val‖ < t.val at lt
    have ht := (norm_nonneg _).trans_lt lt
    rw [eq,D.mark_bd bd] at boundary
    have base : b x ∈ range (b ∘ edge) := by
      rw [rim]
      apply (D.mark_bd bd _).mpr
      intro i hi
      have ne := (D.neighbor_of_mem v (x := b x) hi).1
      apply boundary
      rw [mem_ofPred_eq,D.in_star_iff,D.starRay_coord,ite_eq_right ne,mul_zero,zero_add]
      exact mul_ne_zero ht.ne' ((D.in_star_iff _ _).mp hi)
    obtain ⟨z,hz⟩ := base
    have h : ‖(edge z).val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using! z.property
    rw [← show edge z = x from eb.injective hz,norm_smul_of_nonneg ht.le,h,mul_one] at lt
    exact lt_irrefl _ lt
  refine peak_clear (j.continuous.isClosedEmbedding ij).isEmbedding fj
    ((P.emb.continuous.comp H.r.cont).comp j.continuous)
    (fun x y h => ij (D.closedStar_inj v (mem x) (mem y) h)) side star
    (interior_maximal ?_ (D.K.star_open D.e v)) avoid
  intro z hz
  have ne : Nonempty ↥(D.opposite v) := ⟨b ⟨0,by simp⟩⟩
  obtain ⟨u,t,rfl⟩ := D.starRay_exists v ne z hz
  obtain ⟨x,rfl⟩ := (range_eq_univ.mp rb) u
  exact ⟨conePoint x t,eq x t⟩

include D in
theorem clear_boundary (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) H.interiorSetᶜ := by
  obtain ⟨W,bd⟩ := D.boundary
  obtain ⟨M,mark⟩ := D.marked
  have covered : H.interiorSetᶜ \ range H.curve ⊆ ⋃ v ∈ W \ M, D.star v := by
    rintro x ⟨hx,off⟩
    obtain ⟨i,hi,ne⟩ := not_subset.mp (mt (D.mark_bd mark x).mpr off)
    exact mem_iUnion₂.mpr ⟨i,⟨(D.mark_bd bd x).mp hx hi,ne⟩,hi⟩
  apply FlatCleared.mono _ covered
  refine FlatCleared.cover (toFinite (W \ M)) (fun v hv =>
    D.clear_vertex cf charts v bd hv.1 (disjoint_left.mpr ?_))
  exact fun x h m => hv.2 ((D.mark_bd mark x).mp m h)

end Triangulation

theorem flat_top (H : P.Rise f) (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m)
    (b : range f ⊆ Metric.ball (0 : R3) R) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet := by
  have mark : range H.curve ⊆ H.interiorSetᶜ := by
    rintro _ ⟨s,rfl⟩
    change ¬ H.disk (diskBoundary s) ∈ H.interiorSet
    rw [H.proper h b]
    simp
  obtain ⟨D⟩ := H.triangulate h em ad
  obtain ⟨g,eg,rim,planes⟩ := D.flat_boundary cf (H.embedded h em) mark charts
  exact (D.clear_boundary cf charts).push eg rim planes

end
end WeakSakuma.Presentation.Rise
end
