module

public import Intrexagon.PolySurface

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T : Set X} {U V : Set Y} {W : Set Z} {f g : X → Y} {h : Y → Z}

structure Fit (f : X → Y) (S : Set X) (U : Set Y) : Prop where
  cont : ContinuousOn f S
  bij : BijOn f S U

namespace Fit

theorem maps (p : Fit f S U) : MapsTo f S U := p.bij.mapsTo
theorem inj (p : Fit f S U) : InjOn f S := p.bij.injOn
theorem onto (p : Fit f S U) : SurjOn f S U := p.bij.surjOn
theorem image (p : Fit f S U) : f '' S = U := p.bij.image_eq
theorem comp (q : Fit h U W) (p : Fit f S U) : Fit (h ∘ f) S W :=
  ⟨q.cont.comp p.cont p.maps,q.bij.comp p.bij⟩
theorem congr (p : Fit f S U) (e : EqOn f g S) : Fit g S U :=
  ⟨p.cont.congr e.symm,p.bij.congr e⟩
theorem inclusion (c : ContinuousOn f S) (i : InjOn f S) : Fit f S (f '' S) :=
  ⟨c,i.bijOn_image⟩
theorem refl (S : Set X) : Fit id S S := ⟨continuousOn_id,bijOn_id _⟩
theorem restrict (p : Fit f S U) (i : T ⊆ S) : Fit f T (f '' T) :=
  inclusion (p.cont.mono i) (p.inj.mono i)

theorem inverse [Nonempty X] [T2Space Y] (p : Fit f S U) (k : IsCompact S) :
    Fit (invFunOn f S) U S := by
  have q := p.bij.invOn_invFunOn
  exact ⟨p.image ▸ Poly.inverse_cont k p.cont p.inj q.1,p.bij.symm q.symm⟩

theorem left [Nonempty X] (p : Fit f S U) {x : X} (m : x ∈ S) : invFunOn f S (f x) = x :=
  p.bij.invOn_invFunOn.1 m

theorem right [Nonempty X] (p : Fit f S U) {y : Y} (m : y ∈ U) : f (invFunOn f S y) = y :=
  p.bij.invOn_invFunOn.2 m

theorem compact (p : Fit f S U) (k : IsCompact S) : IsCompact U :=
  p.image ▸ k.image_of_continuousOn p.cont

theorem union (p : Fit f S U) (q : Fit f T V) (c : IsClosed S) (d : IsClosed T)
    (m : U ∩ V ⊆ f '' (S ∩ T)) : Fit f (S ∪ T) (U ∪ V) := by
  have r {x y} (i : x ∈ S) (j : y ∈ T) (e : f x = f y) : x = y := by
    obtain ⟨z,t,b⟩ := m ⟨p.maps i,e.symm ▸ q.maps j⟩
    exact (p.inj i t.1 b.symm).trans (q.inj t.2 j (b.trans e))
  refine ⟨p.cont.union_of_isClosed q.cont c d,p.bij.union q.bij ?_⟩
  rintro x (i|i) y (j|j) e
  · exact p.inj i j e
  · exact r i j e
  · exact (r j i e.symm).symm
  exact q.inj i j e

theorem glue (p : Fit f S U) (q : Fit g T V) (c : IsClosed S) (d : IsClosed T)
    (e : EqOn f g (S ∩ T)) (m : U ∩ V ⊆ f '' (S ∩ T)) :
    ∃ F, Fit F (S ∪ T) (U ∪ V) ∧ EqOn F f S ∧ EqOn F g T := by
  classical
  let F (x : X) := if x ∈ S then f x else g x
  have a : EqOn F f S := fun _ t => ite_eq_left t
  have b : EqOn F g T := by
    intro x h
    by_cases j : x ∈ S
    · exact (a j).trans (e ⟨j,h⟩)
    exact ite_eq_right j
  exact ⟨F,(p.congr a.symm).union (q.congr b.symm) c d
    (by rw [(a.mono inter_subset_left).image_eq]; exact m),a,b⟩

end Fit
end
end Tame

end
