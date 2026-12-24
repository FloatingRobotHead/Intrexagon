module
public import Intrexagon.PolyRules
public import PLStrip
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {U D : Set X} {f : X → Y} {x : X} {A : Set (X →ᵃ[ℝ] Y)}

theorem active [FiniteDimensional ℝ X] (c : ContinuousOn f U) (i : x ∈ U) (fin : A.Finite) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ A, y ∈ U → f y = a y → f x = a x := by
  apply fin.eventually_all.mpr
  intro a _
  by_cases n : f x = a x
  · exact Eventually.of_forall fun _ _ _ => n
  have t : ∀ᶠ y in 𝓝[U] x, f y ≠ a y :=
    ((c x i).sub a.continuous_of_finiteDimensional.continuousWithinAt).eventually_ne
      (sub_ne_zero.mpr n) |>.mono fun _ h => sub_ne_zero.mp h
  exact (eventually_nhdsWithin_iff.mp t).mono fun _ h m e => (h m e).elim

theorem branch_of_finite [FiniteDimensional ℝ X] (c : ContinuousOn f D)
    (o : IsOpen D) (m : D.Nonempty) (fin : A.Finite)
    (w : ∀ y ∈ D, ∃ a ∈ A, f y = a y) :
    ∃ a ∈ A, ∃ B ⊆ D, IsOpen B ∧ B.Nonempty ∧ EqOn f a B := by

  let S (x : X) := {a ∈ A | f x = a x}
  have h : (S '' D).Finite := fin.powerset.subset (image_subset_iff.mpr fun _ _ => sep_subset ..)
  obtain ⟨x,hx,least⟩ := h.exists_minimalFor' S D m
  obtain ⟨a,ha,e⟩ := w x hx
  obtain ⟨B,p,q,r⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) (active c hx fin))
  refine ⟨a,ha,B,p.trans inter_subset_left,q,⟨x,r⟩,?_⟩
  intro y hy
  obtain ⟨u,v⟩ := p hy
  have j : S y ⊆ S x := fun b hb => ⟨hb.1,v b hb.1 u hb.2⟩
  exact (show a ∈ S y from least u j (show a ∈ S x from ⟨ha,e⟩)).2

theorem Form.branch [FiniteDimensional ℝ X] (p : Form U f) (c : ContinuousOn f U)
    (o : IsOpen D) (m : D.Nonempty) (s : D ⊆ U) :
    ∃ a : X →ᵃ[ℝ] Y, ∃ B ⊆ D, IsOpen B ∧ B.Nonempty ∧ EqOn f a B := by
  obtain ⟨A,t,w⟩ := p
  obtain ⟨a,_,h⟩ := branch_of_finite (c.mono s) o m t fun x l => w x (s l)
  exact ⟨a,h⟩

theorem affine_inj {a : X →ᵃ[ℝ] Y} (i : InjOn a D) (m : D ∈ 𝓝 x) : Injective a := by
  intro u v e
  have t (y : X) : ∀ᶠ s : ℝ in 𝓝 0, AffineMap.lineMap x y s ∈ D :=
    (AffineMap.lineMap_continuous.tendsto' 0 x (AffineMap.lineMap_apply_zero x y)).eventually m
  obtain ⟨s,h,k,l⟩ := ((t u).and (t v)).exists_gt
  have eq := i k l (by rw [a.apply_lineMap,a.apply_lineMap,e])
  exact AffineMap.homothety_injective x h.ne' eq

end
end Tame.Poly
end
