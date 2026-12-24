module

public import Intrexagon.MarkedTopology

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable {A B : Set U} {K : Set U} {O : Set (U × V)}

def CheckGraph (f : U ≃ₜ V) (K A : Set U) (O : Set (U × V)) :=
  ∀ x ∈ K, x ∉ A → (x,f x) ∈ O

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem CheckGraph.replace (h : CheckGraph f K A O)
    (k : IsCompact K) (o : IsOpen O) (c : Tendsto (fun n => (pair (F n)).1) atTop (𝓝 (pair f).1))
    (a : A.Finite)
    (s : ∀ x ∈ A, ∃ E ∈ 𝓝 x, ∀ᶠ n in atTop, EqOn (F n) f E) :
    ∀ᶠ n in atTop, CheckGraph (F n) K A O ∧ EqOn (F n) f A := by
  choose E e t using s
  let D := ⋃ x : A, interior (E x x.property)
  have od : IsOpen D := isOpen_iUnion fun _ => isOpen_interior
  have sub : A ⊆ D := fun x m => mem_iUnion.mpr
    ⟨⟨x,m⟩,mem_interior_iff_mem_nhds.mpr (e x m)⟩
  have g : ∀ᶠ n in atTop, EqOn (F n) f D := by
    have := a.fintype
    filter_upwards [eventually_all.mpr (fun x : A => t x x.property)] with n u z d
    obtain ⟨x,m⟩ := mem_iUnion.mp d
    exact u x (interior_subset m)
  let I := ContinuousMap.id U
  have i : MapsTo (I.prodMk (pair f).1) (K \ D) O :=
    fun _ m => h _ m.1 (fun u => m.2 (sub u))
  have p := (ContinuousMap.continuous_prodMk.tendsto (I,(pair f).1)).comp
    ((tendsto_const_nhds (x := I)).prodMk_nhds c)
  filter_upwards [g,p.eventually (ContinuousMap.eventually_mapsTo (k.diff od) o i)] with n w u
  refine ⟨?_,w.mono sub⟩
  intro x m d
  by_cases j : x ∈ D
  · rw [w j]
    exact h x m d
  exact u ⟨m,j⟩

omit [NormedSpace ℝ U] [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem check_pull {T : U ≃ₜ V} {S : Set (U × W)} :
    CheckGraph g (T '' K) (T '' A) ((fun p => (T.symm p.1,p.2)) ⁻¹' S) ↔
      CheckGraph (T.trans g) K A S := by
  constructor
  · intro h x m d
    have e := h _ (mem_image_of_mem T m) (mt T.injective.mem_set_image.mp d)
    rwa [mem_preimage,T.symm_apply_apply] at e
  rintro h _ ⟨x,m,rfl⟩ b
  rw [mem_preimage,T.symm_apply_apply]
  exact h x m (fun n => b (mem_image_of_mem T n))

end
end Tame.PL

end
