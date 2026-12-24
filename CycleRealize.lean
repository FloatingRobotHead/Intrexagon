module
public import CycleParameter
public import CycleGraph
public import TerminalCells

@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Segments (B : Set E) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → E), B = ⋃ j, segment ℝ (a j) (b j)

open scoped Classical

theorem Segments.hulls
    {B : Set E} (h : Segments B) : FiniteHulls B 2 := by
  obtain ⟨J,inst,a,b,rfl⟩ := h
  refine finite_hulls (s := fun j => {a j,b j}) (toFinite univ) ?_ (by simp [convexHull_pair])
  intro j _
  refine ⟨by simp,?_⟩
  by_cases h : a j = b j
  · simp [h]
  exact (ncard_pair h).le

theorem SegmentCycle.realize [Finite D] (r s : D → D)
    (ri : Involutive r) (si : Involutive s) (rn : ∀ x, r x ≠ x) (sn : ∀ x, s x ≠ x)
    (a b : D → E) (next : ∀ x, a (s (r x)) = b x)
    (only : ∀ x y, a x = a y → x = y ∨ x = s y) (ne : ∀ x, a x ≠ b x)
    (meet : ∀ i j, i ≠ j → i ≠ r j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i) :
    ∃ (P : Set D) (L : Type) (_ : Fintype L) (γ : L → T → E),
      (∀ x, x ∈ P ∨ r x ∈ P) ∧ (∀ x ∈ P, r x ∉ P) ∧
      (∀ x ∈ P, s x ∉ P) ∧ MapsTo (s ∘ r) P P ∧
      (∀ i, IsEmbedding (γ i)) ∧ (∀ i, Segments (range (γ i))) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ d ∈ P, segment ℝ (a d) (b d)) = ⋃ i, range (γ i) := by
  obtain ⟨L,fin,n,nz,e,inj,dis,cov,rev,step⟩ := cycle_graph r s ri si rn sn
  let : ∀ l, NeZero (n l) := nz
  let P := ⋃ i, range (e i)
  have advance (l i) : a (e l (i+1)) = b (e l i) := by rw [step,next]
  have vertex (l i m j) (h : a (e l i) = a (e m j)) : e l i = e m j := by
    refine (only _ _ h).resolve_right fun eq => rev m j l (i-1) ?_
    apply si.injective
    rw [← step,sub_add_cancel,eq]
  have one (l) : ∃ γ : T → E, IsEmbedding γ ∧
      range γ = ⋃ i, segment ℝ (a (e l i)) (b (e l i)) := by
    simp_rw [← advance]
    refine circle (fun i => a (e l i)) (fun i => by rw [advance]; exact ne _)
      (fun i j h => inj _ (vertex _ _ _ _ h)) ?_
    simp only [advance]
    exact fun i j d => meet _ _ ((inj l).ne d) (rev l i l j)
  choose γ emb im using one
  refine ⟨P,L,fin,γ,?_,?_,?_,?_,emb,fun l => ⟨_,inferInstance,a ∘ e l,b ∘ e l,im l⟩,?_,?_⟩
  · intro x
    obtain ⟨l,i,h|h⟩ := cov x
    · exact .inl (mem_iUnion.mpr ⟨l,i,h⟩)
    exact .inr (mem_iUnion.mpr ⟨l,i,h⟩)
  · intro x hx hy
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨m,j,h⟩ := mem_iUnion.mp hy
    exact rev m j l i h
  · intro x hx hy
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨m,j,h⟩ := mem_iUnion.mp hy
    apply rev m j l (i-1)
    rw [h,← sub_add_cancel i 1,step,si,sub_add_cancel]
  · intro x hx
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨l,i+1,step l i⟩
  · intro l m d
    rw [im,im]
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have diff (u v) : e l u ≠ e m v := fun eq =>
      disjoint_left.mp (dis l m d) ⟨u,eq⟩ (mem_range_self v)
    have endpoint (k r) (h : x = a (e k r) ∨ x = b (e k r)) :
        ∃ t, x = a (e k t) := by
      rw [← advance] at h
      exact h.elim (fun e => ⟨r,e⟩) (fun e => ⟨r+1,e⟩)
    obtain ⟨u,hu⟩ := endpoint _ _ (meet _ _ (diff i j) (rev _ _ _ _) _ hi hj)
    obtain ⟨v,hv⟩ := endpoint _ _ (meet _ _ (diff i j).symm (rev _ _ _ _) _ hj hi)
    exact diff u v (vertex _ _ _ _ (hu.symm.trans hv))
  simp only [im,P,biUnion_iUnion,biUnion_range]

end
end WeakSakuma
end
