module
public import PeakModel
public import FlatSpan

@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U V : Set X}

def KeepsPlanes (q : X → R3) (g : X → X) : Prop :=
  ∀ S : Set X, FlatCover (q '' S) 2 → FlatCover (q '' (g '' S)) 2

def FlatCleared (q : X → R3) (B C U : Set X) : Prop :=
  ∃ g : X → X, IsClosedEmbedding g ∧ KeepsPlanes q g ∧ EqOn g id C ∧
    ∀ x, g x ∈ B → g x = x ∧ (x ∈ U → x ∈ C)

theorem FlatCleared.mono (h : FlatCleared q B C V) (le : U \ C ⊆ V) : FlatCleared q B C U := by
  obtain ⟨f,e,p,fix,ok⟩ := h
  exact ⟨f,e,p,fix,fun x hx => ⟨(ok x hx).1,fun a => by_contra fun n => n ((ok x hx).2 (le ⟨a,n⟩))⟩⟩

theorem FlatCleared.union (l : FlatCleared q B C U) (r : FlatCleared q B C V) :
    FlatCleared q B C (U ∪ V) := by
  obtain ⟨f,ef,pf,fixf,hf⟩ := l
  obtain ⟨g,eg,pg,fixg,hg⟩ := r
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro S h
    rw [image_comp]
    exact pg _ (pf _ h)
  · intro x hx
    change g (f x) = x
    rw [show f x = x from fixf hx]
    exact fixg hx
  intro x h
  obtain ⟨eq,hr⟩ := hg (f x) h
  have h' : f x ∈ B := eq ▸ (show g (f x) ∈ B from h)
  obtain ⟨same,hl⟩ := hf x h'
  rw [same] at hr
  exact ⟨eq.trans same,fun a => a.elim hl hr⟩

theorem FlatCleared.cover {J : Type} {s : Set J} {A : J → Set X} (fin : s.Finite)
    (part : ∀ j ∈ s, FlatCleared q B C (A j)) : FlatCleared q B C (⋃ j ∈ s, A j) := by
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨id,.id,fun S h => by simpa using h,fun _ _ => rfl,fun _ _ => ⟨rfl,False.elim⟩⟩
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact (part i (mem_insert i s)).union (ih fun j hj => part j (mem_insert_of_mem i hj))

theorem FlatCleared.push {a : T → X} {f : StandardDisk → X}
    (h : FlatCleared q Uᶜ (range a) Uᶜ)
    (ef : IsClosedEmbedding f) (edge : ∀ s, f (diskBoundary s) = a s)
    (planes : FlatCover (range (q ∘ f)) 2) : FlatSpan q a U := by
  obtain ⟨g,eg,keep,fix,out⟩ := h
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro s
    rw [comp_apply,edge]
    exact fix (mem_range_self s)
  · intro z hz
    by_contra he
    obtain ⟨eq,s⟩ := out (f z) he
    obtain ⟨t,et⟩ := s (eq ▸ (show g (f z) ∈ Uᶜ from he))
    have e : diskBoundary t = z := ef.injective ((edge t).trans et)
    rw [← e,diskBoundary,diskPoint_norm] at hz
    simp at hz
  rw [range_comp,range_comp]
  rw [range_comp] at planes
  exact keep _ planes

end
end WeakSakuma
end
