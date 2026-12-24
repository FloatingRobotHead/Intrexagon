module

public import LocalCrossing

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Crossing
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X}
    {U S : Set X} {C : T → X}

theorem LocalCrossing.resolve_in {K : Type} [Fintype K] {a b : K → T → StandardDisk}
    (g : ∀ i, LocalCrossing f U (a i) (b i))
    (dis : ∀ i, Disjoint (range (a i)) (range (b i)))
    (apart : ∀ i j, i ≠ j → Disjoint (range (g i).chart) (range (g j).chart))
    (locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ i, z ∈ range (a i) ∪ range (b i))
    (cf : Continuous f) (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U)
    (old : range f ⊆ S) (inS : ∀ i r, range ((g i).box r ∘ north) ⊆ S) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U) ∧ range d ⊆ S := by
  let A := annuli g dis apart
  let strip (k : K × Bool) := (g k.1).box k.2 ∘ north
  let mate (k : K × Bool) := (k.1,!k.2)
  have invol : Involutive mate := by intro k; simp [mate]
  have sub (k : K × Bool) : range (strip k) ⊆ range (g k.1).chart :=
    (range_comp_subset_range _ _).trans ((g k.1).sub k.2)
  have sep (k l : K × Bool) (ne : k ≠ l) : Disjoint (range (strip k)) (range (strip l)) := by
    by_cases e : k.1 = l.1
    · obtain ⟨i,r⟩ := k
      obtain ⟨j,s⟩ := l
      change i = j at e
      subst j
      have d : Disjoint (range ((g i).chart ∘ north)) (range ((g i).chart ∘ east)) := by
        rw [range_comp,range_comp]
        exact disjoint_image_of_injective (g i).emb.injective strips.2.2
      cases r <;> cases s
      · exact (ne rfl).elim
      · exact d
      · exact d.symm
      exact (ne rfl).elim
    exact (apart _ _ e).mono (sub _) (sub _)
  have unique {i z w} (hz : z ∈ A.body i) (e : f (A.piece i z) = f w) : A.piece i z = w := by
    by_contra ne
    obtain ⟨j,h⟩ := (locus _).mp ⟨w,ne,e⟩
    have outside (k) : A.piece i z ∉ range (fun s => A.band k (s,halfLevel)) := by
      rintro ⟨s,eq⟩
      exact A.cut k s _ (by change (0:ℝ) < 1/2; norm_num) (by change (1:ℝ)/2 < 1; norm_num)
        i ⟨z,hz,eq.symm⟩
    rw [← (g j).left.center,← (g j).right.center] at h
    exact h.elim (outside (j,false)) (outside (j,true))
  let piece i := f ∘ A.piece i
  have separate (i j) (ne : i ≠ j) : Disjoint (piece i '' A.body i) (piece j '' A.body j) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    exact disjoint_left.mp (A.piece_apart _ _ ne) ⟨z,hz,rfl⟩ ⟨w,hw,unique hw e⟩
  have start (c : Σ v, A.Holes v) (s) :
      strip (A.labels c) (s,0) = piece c.1 ((A.frame c.1).hole c.2 (diskBoundary s)) := by
    dsimp only [strip,comp_apply]
    rw [north_in,(g _).axis]
    exact congrArg f ((congrFun (A.coord c.2) _).trans (A.outer_bd _ s)).symm
  have finish (k) : range (fun s => strip k (s,1)) =
      range (piece (some (mate k)) ∘ diskBoundary) := by
    have eq : (fun s => strip k (s,1)) = f ∘ (fun s => A.band (mate k) (s,1)) := by
      funext s
      dsimp only [strip,comp_apply]
      rw [north_out,(g _).flip,(g _).axis]
      rfl
    rw [eq,range_comp,A.seam]
    exact (range_comp f _).symm
  let G : SurgeryData X := {
    V := Option (K × Bool)
    holes := A.Holes
    frame := A.frame
    f := piece
    cf := fun v => cf.comp (A.piece_emb v).continuous
    inj := fun v _ hz _ _ h => (A.piece_emb v).injective (unique hz h)
    pairwise := separate
    target := fun c => some (mate (A.labels c))
    uniq := (Option.some_injective _).comp (invol.injective.comp A.labels.injective)
    strip := strip ∘ A.labels
    emb := fun _ => ((g _).box_emb _).comp strips.1
    apart := fun _ _ h => sep _ _ (A.labels.injective.ne h)
    start := start
    finish := fun c => finish (A.labels c)
    contact := by
      rintro c j _ ⟨⟨s,t⟩,rfl⟩ mem
      have same (i) (h : strip (A.labels c) (s,t) ∈ piece i '' A.body i) : j = i :=
        by_contra fun ne => disjoint_left.mp (separate _ _ ne) mem h
      by_cases z : t = 0
      · subst t
        refine .inl ⟨same _ ?_,s,rfl⟩
        rw [start]
        exact mem_image_of_mem _ (((A.frame _).edge _ _).mpr ⟨s,rfl⟩)
      by_cases o : t = 1
      · subst t
        obtain ⟨u,e⟩ := (finish (A.labels c)).subset (mem_range_self s)
        exact .inr ⟨same _ ⟨_,(A.frame _).outside u,e⟩,u,e⟩
      obtain ⟨l,r,d,h⟩ := north_inside t z o
      obtain ⟨w,_,e⟩ := mem
      have mid := (g (A.labels c).1).axis_test (A.labels c).2 s (lo t) (hi t)
        l (r.trans (d.trans h)) (l.trans (r.trans d)) h ⟨A.piece j w,e⟩
      exact (mid.elim r.ne d.ne').elim }
  obtain ⟨d,cap,_⟩ := G.fill univ (subset_univ _)
  have root : none ∈ (univ : Set G.V) \ G.targets univ := by
    refine ⟨mem_univ _,?_⟩
    rintro ⟨c,_,h⟩
    cases h
  obtain ⟨ed,rim,im⟩ := cap none root
  have edge (s) : d none (diskBoundary s) = C s := (rim s).trans (bd s)
  refine ⟨d none,ed,edge,?_,?_⟩
  · intro z hz
    obtain ⟨v,_,⟨w,_,e⟩|⟨c,h⟩⟩ := im (mem_range_self z)
    · rcases disk_cases (A.piece v w) with ⟨s,eq⟩|m
      · exact (no_edge hz s (ed.injective ((edge s).trans
          ((bd s).symm.trans ((congrArg f eq).trans e))))).elim
      exact e ▸ prop _ m
    exact (g _).safe (sub (A.labels ⟨v,c⟩) h)
  intro x hx
  obtain ⟨v,_,⟨w,_,e⟩|⟨c,h⟩⟩ := im hx
  · exact old ⟨A.piece v w,e⟩
  exact inS (A.labels ⟨v,c⟩).1 (A.labels ⟨v,c⟩).2 h

end
end WeakSakuma
end
