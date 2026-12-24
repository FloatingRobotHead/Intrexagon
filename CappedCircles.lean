module

public import MixedFrame
public import ProjectedCircles
public import SimplexHulls
public import FlatCap
public import FlatExist

@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Position
noncomputable section

structure CappedPair {X : Type} [TopologicalSpace X] (f : StandardDisk → X) (U : Set X)
    (γ η : T → StandardDisk) : Prop where
  emb : IsEmbedding γ
  cont : Continuous η
  dis : Disjoint (range γ) (range η)
  agree : ∀ s, f (η s) = f (γ s)
  projected : IsEmbedding (f ∘ γ)
  cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
    ∀ s, d (diskBoundary s) = γ s
  other : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
    ∀ s, d (diskBoundary s) = η s
  inside : range (f ∘ γ) ⊆ U

namespace Position.Decomposition
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

theorem capped {u : Orientation M.V} {v : M.V → R3}
    (F : Decomposition M.K v M.W (doubleCoords M.coord E.shadow))
    (inj : u.Coherent M.K) {G} (field : F.Field u G) (protect : M.Protected E) (two : AtMostTwo E.shadow) :
    ∃ (L : Type) (_ : Fintype L) (γ η : L → T → StandardDisk),
      (∀ i, CappedPair E.shadow U (γ i) (η i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (E.shadow ∘ γ i)) (range (E.shadow ∘ γ j))) ∧
      ∀ z, (∃ w, z ≠ w ∧ E.shadow z = E.shadow w) ↔
        ∃ i, z ∈ range (γ i) ∪ range (η i) := by
  classical
  obtain ⟨L,inst,δ,emb,seg,sep,sub,cov,avoid⟩ := projected_circles M.coord F inj
    (fun i => right_ne_zero_of_mul (field.branch_sign i (.inl ⟨rfl,rfl⟩)).ne)
  have mem (i s) : δ i s ∈ ⋃ j, range (δ j) := mem_iUnion.mpr ⟨i,s,rfl⟩
  choose z hit eq using fun i s => sub (mem i s)
  let γ i s := (z i s).1
  let η i s := (z i s).2
  have ne i s : γ i s ≠ η i s := (hit i s).1
  have agree i s : E.shadow (η i s) = E.shadow (γ i s) := (hit i s).2.symm
  have unique {i j s t} (e : E.shadow (γ i s) = E.shadow (γ j t)) : i = j ∧ s = t := by
    have same : δ i s = δ j t := by
      by_cases h : γ i s = γ j t
      · have k : η i s = η j t :=
          two _ _ _ (ne i s) (h.symm ▸ ne j t) (agree i s).symm (e.trans (agree j t).symm)
        rw [← eq,← eq]
        exact congrArg _ (Prod.ext h k)
      have l := two _ _ _ (ne i s) h (agree i s).symm e
      have r := two _ _ _ (ne j t) (Ne.symm h) (agree j t).symm e.symm
      have swap : (δ i s).swap = δ j t := by
        rw [← eq,← eq]
        change pairCoords M.coord (η i s,γ i s) = pairCoords M.coord (γ j t,η j t)
        rw [l,r]
      exact (avoid _ (mem i s) (swap.symm ▸ mem j t)).elim
    obtain rfl : i = j := Classical.byContradiction fun d =>
      disjoint_left.mp (sep i j d) ⟨s,same⟩ (mem_range_self t)
    exact ⟨rfl,(emb _).injective same⟩
  have lift (i) (d : T → StandardDisk) (P : Coords M.V →L[ℝ] (M.V → ℝ))
      (hd : ∀ s, (M.coord (d s)).val = P (δ i s)) (one : Injective d) :
      IsEmbedding d ∧ ∃ c : StandardDisk → StandardDisk, IsClosedEmbedding c ∧
        ∀ s, c (diskBoundary s) = d s := by
    have h : Subtype.val ∘ M.coord ∘ d = P ∘ δ i := funext hd
    have cd : Continuous d := (IsEmbedding.subtypeVal.comp M.coord.isEmbedding).continuous_iff.mpr
      (show Continuous (Subtype.val ∘ M.coord ∘ d) by rw [h]; exact P.continuous.comp (emb i).continuous)
    have poly : Segments (range fun s => (M.coord (d s)).val) := by
      change Segments (range (Subtype.val ∘ M.coord ∘ d))
      rw [h,range_comp]
      obtain ⟨J,fin,a,b,m⟩ := seg i
      refine ⟨J,fin,P ∘ a,P ∘ b,?_⟩
      rw [m,image_iUnion]
      exact iUnion_congr fun j => image_segment ℝ P.toLinearMap.toAffineMap (a j) (b j)
    obtain ⟨C⟩ := flat_loop_of_hulls M.coord (M.K.hulls M.dim) poly.hulls
    exact ⟨(cd.isClosedEmbedding one).isEmbedding,C.cap (cd.isClosedEmbedding one)⟩
  refine ⟨L,inst,γ,η,?_,?_,?_⟩
  · intro i
    have proj : Injective (E.shadow ∘ γ i) := fun _ _ h => (unique h).2
    obtain ⟨left,cap⟩ := lift i (γ i) (ContinuousLinearMap.fst ℝ _ _)
      (fun s => congrArg Prod.fst (eq i s)) (proj.of_comp)
    obtain ⟨right,other⟩ := lift i (η i) (ContinuousLinearMap.snd ℝ _ _)
      (fun s => congrArg Prod.snd (eq i s)) (fun s t h => proj
        ((agree i s).symm.trans ((congrArg E.shadow h).trans (agree i t))))
    refine ⟨left,right.continuous,?_,agree i,
      ((E.continuous.comp left.continuous).isClosedEmbedding proj).isEmbedding,cap,other,?_⟩
    · apply disjoint_left.mpr
      rintro _ ⟨s,rfl⟩ ⟨t,h⟩
      obtain rfl : t = s := proj ((agree i t).symm.trans (congrArg E.shadow h))
      exact ne i t h.symm
    rintro _ ⟨s,rfl⟩
    have small : ‖(γ i s).val‖ < M.b :=
      lt_of_not_ge fun h => ne i s (protect _ _ h (agree i s).symm)
    exact E.inside _ ((small.trans M.lt).trans M.small)
  · intro i j n
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    exact n (unique h.symm).1
  intro y
  constructor
  · rintro ⟨w,n,h⟩
    rcases cov (pairCoords M.coord (y,w)) ⟨(y,w),⟨n,h⟩,rfl⟩ with u|u
    · obtain ⟨i,s,m⟩ := mem_iUnion.mp u
      exact ⟨i,.inl ⟨s,M.coord.injective (Subtype.ext (congrArg Prod.fst ((eq i s).trans m)))⟩⟩
    obtain ⟨i,s,m⟩ := mem_iUnion.mp u
    exact ⟨i,.inr ⟨s,M.coord.injective (Subtype.ext (congrArg Prod.snd ((eq i s).trans m)))⟩⟩
  rintro ⟨i,⟨s,rfl⟩|⟨s,rfl⟩⟩
  · exact ⟨_,ne i s,(agree i s).symm⟩
  exact ⟨_,(ne i s).symm,agree i s⟩

end Position.Decomposition
end
end WeakSakuma
end
