module

public import StripRange
public import CappedCircles
public import FlatTools

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Crossing
noncomputable section

variable {X : Type} [TopologicalSpace X] {f : StandardDisk → X}
    {U : Set X} {q : X → R3}

variable [T2Space X] {C : T → X}

theorem flat_resolve {K : Type} [Fintype K] {a b : K → T → StandardDisk}
    (pair : ∀ i, CappedPair f U (a i) (b i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (f ∘ a i)) (range (f ∘ a j)))
    (locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ i, z ∈ range (a i) ∪ range (b i))
    (fc : ∀ i, ∀ W : Set X, IsOpen W → range (f ∘ a i) ⊆ W →
      ∃ g : LocalCrossing f U (a i) (b i), range g.chart ⊆ W ∧
        ∀ c : Bool, FlatCover (range (fun p : T × I => q (g.box c (p.1,lo p.2,hi p.2)))) 2)
    (cf : Continuous f) (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U)
    (old : FlatCover (range (q ∘ f)) 2) :
    ∃ e : StandardDisk → X, IsClosedEmbedding e ∧
      (∀ s, e (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → e z ∈ U) ∧ FlatCover (range (q ∘ e)) 2 := by
  classical
  obtain ⟨W,op,sub,dis⟩ := finite_disjoint_neighborhoods (fun i => range (f ∘ a i))
    (fun i => isCompact_range (pair i).projected.continuous) sep
  choose g bound flat using (fun i => fc i (W i) (op i) (sub i))
  let joined (k : K × Bool) := range (q ∘ (g k.1).box k.2 ∘ north)
  let pieces := range (q ∘ f) ∪ ⋃ k, joined k
  have cover : FlatCover pieces 2 :=
    old.union (flatCover_iUnion (fun k : K × Bool => flat k.1 k.2))
  have keep : range f ⊆ q ⁻¹' pieces := by
    rintro _ ⟨z,rfl⟩
    exact .inl ⟨z,rfl⟩
  obtain ⟨d,em,rim,inside,sub⟩ := LocalCrossing.resolve_in g (fun i => (pair i).dis)
    (fun i j ne => (dis i j ne).mono (bound i) (bound j)) locus cf bd prop keep
    (fun i b _ ⟨p,e⟩ => .inr (mem_iUnion.mpr ⟨(i,b),p,congrArg q e⟩))
  refine ⟨d,em,rim,inside,cover.mono ?_⟩
  rintro _ ⟨z,rfl⟩
  exact sub (mem_range_self z)

end
end WeakSakuma
end
