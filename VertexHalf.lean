module

public import RearKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section

theorem thin_cover {τ : ℝ} {ι Y : Type*} [Countable ι] [TopologicalSpace Y] [T2Space Y]
    {f : FrameBase τ → Y} (c : Continuous f)
    (A : ι → Set (FrameBase τ)) (small : ∀ i, IsCompact (A i) ∧ IsTotallyDisconnected (A i))
    (inj : ∀ i b, InjOn f (A i ∩ half τ b)) :
    ∃ D : Set (Set Y), D.Countable ∧
      (∀ B ∈ D, IsCompact B ∧ IsTotallyDisconnected B) ∧
      ∀ i x, x ∈ A i → f x ∈ ⋃₀ D := by
  let F (p : ι × Bool) := f '' (A p.1 ∩ half τ p.2)
  refine ⟨range F, countable_range F, ?_, ?_⟩
  · rintro _ ⟨⟨i,b⟩, rfl⟩
    exact thin_half_image b (small i).1 (small i).2 c (inj i b)
  intro i x hx
  obtain ⟨b,hb⟩ := half_cover x
  exact mem_sUnion.mpr ⟨F (i,b), mem_range_self _, x, ⟨hx,hb⟩, rfl⟩

end
end Tame.Ray.Box.Rear

end
