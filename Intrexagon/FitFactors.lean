module

public import Intrexagon.Fit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {B : Set Z} {S : Set X} {T : Set Y} {f : Z → X} {g : Z → Y}

theorem Fit.factors [T2Space X] [Nonempty X] [Nonempty Y]
    (k : IsCompact B) (c : ContinuousOn f B) (d : ContinuousOn g B)
    (s : f '' B = S) (t : g '' B = T)
    (v : ∀ x ∈ B, ∀ y ∈ B, f x = f y ↔ g x = g y) :
    ∃ h, Fit h S T ∧ ∀ x ∈ B, h (f x) = g x := by
  let p (x) := (f x,g x)
  let D := p '' B
  have m : IsCompact D := k.image_of_continuousOn (c.prodMk d)
  have a : Fit Prod.fst D S := by
    refine ⟨continuous_fst.continuousOn,?_,?_,?_⟩
    · rintro _ ⟨x,i,rfl⟩; exact s.subset (mem_image_of_mem _ i)
    · rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ e
      exact Prod.ext e ((v _ i _ j).mp e)
    intro x i
    obtain ⟨z,b,rfl⟩ := s.symm.subset i
    exact ⟨_,mem_image_of_mem _ b,rfl⟩
  have b : Fit Prod.snd D T := by
    refine ⟨continuous_snd.continuousOn,?_,?_,?_⟩
    · rintro _ ⟨x,i,rfl⟩; exact t.subset (mem_image_of_mem _ i)
    · rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ e
      exact Prod.ext ((v _ i _ j).mpr e) e
    intro y i
    obtain ⟨z,j,rfl⟩ := t.symm.subset i
    exact ⟨_,mem_image_of_mem _ j,rfl⟩
  exact ⟨_,b.comp (a.inverse m),fun x i => congrArg (@Prod.snd X Y) (a.left (mem_image_of_mem _ i))⟩

end
end Tame

end
