module

public import StarTarget
public import Link
public import Relative

@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block} {O : Set ↥K.points}

theorem boundary_charts (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (old : HasBoundaryCharts Oᶜ)
    (edges : Frontier.EdgeCharts K Oᶜ) :
    HasBoundaryCharts (regularPart r.q O)ᶜ := by
  classical
  intro x hx
  by_cases reg : ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e
  · have xb : r.q x ∈ Oᶜ := fun h => hx ⟨h,reg⟩
    obtain ⟨e,src,eq⟩ := reg
    refine BoundaryChartAt.pullback (e := e) (D := Oᶜ) src ?_ ?_
    · intro y hy
      rw [← show r.q y = e y from congrFun eq y]
      exact ⟨fun h h' => h ⟨h',e,hy,eq⟩,fun h h' => h h'.1⟩
    rw [← show r.q x = e x from congrFun eq x]
    exact old _ xb
  let A := L.labels B x
  have hA : A.Nonempty := L.labels_nonempty full x
  have tied : ∀ i ∈ A, (r.q x).val i = a := L.labels_eq_of_irregular full tr r large x reg
  obtain ⟨w,hw⟩ := large (r.q x)
  have hn : w ∉ A := fun h => hw.ne' (tied w h)
  let k := Frontier.product K A hA a w hn
  have model := L.chart tr r x
  rw [L.target_region x] at model
  obtain ⟨e,proj⟩ := model
  let F : Set ↥(Frontier.region K A a) :=
    {p | p.val ∈ Oᶜ ∨ Frontier.height A hA a p.val.val = 0}
  have nb := L.incident_neighborhood full x
  refine BoundaryChartAt.of_subspace (D := F) isOpen_interior nb interior_subset e ?_ ?_
  · intro p hp
    change ¬ (r.q p.val ∈ O ∧ ∃ d : OpenPartialHomeomorph B.X ↥K.points,
      p.val ∈ d.source ∧ r.q = d) ↔
      (e p).val ∈ Oᶜ ∨ Frontier.height A hA a (e p).val.val = 0
    have nn := (Frontier.mem_region A hA a (e p).val).mp (e p).property
    rw [L.regular_nearby_iff full tr r large x p.val hp,← proj p]
    constructor
    · intro h
      by_cases o : (e p).val ∈ O
      · exact .inr (le_antisymm (le_of_not_gt (fun lt => h ⟨o,lt⟩)) nn)
      exact .inl o
    rintro (h|h) ⟨o,lt⟩
    · exact h o
    exact lt.ne' h
  let z := e ⟨x,interior_subset nb⟩
  have ex : z.val = r.q x := proj _
  have zu : z.val ∈ Frontier.source K A hA a w := by
    rw [ex]
    exact Frontier.mem_source K A hA a w L.pos (r.q x) tied hw
  obtain ⟨g,src,act⟩ := chart_on_open (Frontier.open_source K A hA a w) zu
    ((Frontier.open_target K A hA a w).isOpenEmbedding_subtypeVal.comp k.isOpenEmbedding)
  refine BoundaryChartAt.of_product (z := z) (D := Subtype.val ⁻¹' Oᶜ) g src ?_ ?_ ?_
  · intro p hp
    rw [(act p hp).choose_spec]
    exact Frontier.mem_region A hA a p
  · intro p hp
    obtain ⟨hu,hg⟩ := act p.val hp
    rw [hg]
    exact or_congr (edges.support _ p.val
      (Frontier.support_shift A w _ _ hu.1 hu.2)).symm Iff.rfl
  rw [(act z.val src).choose_spec]
  change SectionChart _ (k ⟨z.val,zu⟩).val.1
  have center : (k ⟨z.val,zu⟩).val.1.val.val = (r.q x).val := by
    change Frontier.shift A w z.val.val (-Frontier.height A hA a z.val.val) = _
    rw [ex,Frontier.height_zero A hA a _ tied,neg_zero,Frontier.shift_zero]
  refine Frontier.section_of_edges edges A hA L.pos _ ?_ w ?_
  · rw [center]; exact tied
  rw [center]; exact hw

end
end WeakSakuma.StarGraph
end
