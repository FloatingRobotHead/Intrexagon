module

public import FlatLimitSides

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.FlatLimit
open Set Filter Topology Rear
noncomputable section
variable {K : Knot} {H I : Set Space} {P : Space} {t : ℝ}

def exclusions (K : Knot) : Set (Set Space) :=
  ⋃ P ∈ Mixed.endpoints K, supportLines K P ∪
    ⋃ H ∈ Support.planes K, ⋃ I ∈ {I | SectionInterval K H I},
      (fun Y => axisLine P (Y-P)) '' (I ∩ K.activeImage H)

theorem countable_exclusions (K : Knot) : (exclusions K).Countable := by
  apply (Mixed.countable_endpoints K).biUnion
  intro P _
  apply Countable.union ((small _ _).union (small _ _))
  apply (Support.countable_planes K).biUnion
  intro H hp
  apply (countable_sections K H).biUnion
  intro I hi
  exact (section_active_finite hp hi).countable.image _

theorem straddles {B U : Space}
    (away : axisLine B U ∉ exclusions K) (hp : P ∈ Mixed.endpoints K)
    (listed : H ∈ Support.planes K) (hi : SectionInterval K H I)
    (plane : P ∈ H) (off : P ∉ I) (hit : K.curve t ∈ I)
    (p : P ∈ axisLine B U) (x : K.curve t ∈ axisLine B U) :
    Straddles K H P t := by
  have ne : P ≠ K.curve t := fun e => off (e.symm ▸ hit)
  by_contra fail
  apply away
  rw [← chord_line p x ne]
  apply mem_biUnion hp
  rcases active_or_weak (listed_closed listed) (hi.on_plane hit) fail with active|weak
  · right
    exact mem_biUnion listed (mem_biUnion (show I ∈ {I | SectionInterval K H I} from hi)
      ⟨_,⟨hit,active⟩,rfl⟩)
  obtain ⟨A⟩ := plane_equation (K := K) ⟨H,listed⟩
  exact Or.inl (weak_mem A plane ne weak)

theorem both (hi : SectionInterval K H I) (hit : K.curve t ∈ I)
    (h : Straddles K H P t) {X : Space →ₗ[ℝ] ℝ} (eq : X (K.curve t - P) = 0)
    (non : ∃ C ∈ H, X (C-P) ≠ 0) :
    (∃ᶠ e in 𝓝 t, K.curve e ∈ I ∧ X (K.curve e - P) < 0) ∧
    (∃ᶠ e in 𝓝 t, K.curve e ∈ I ∧ 0 < X (K.curve e - P)) := by
  have near := hi.near hit h.1
  constructor
  · intro bad
    obtain ⟨e,⟨mem,no⟩,_,neg⟩ := (h.2 X eq non _ (near.and bad)).1
    exact no ⟨mem,neg⟩
  intro bad
  obtain ⟨e,⟨mem,no⟩,_,pos⟩ := (h.2 X eq non _ (near.and bad)).2
  exact no ⟨mem,pos⟩

end
end Tame.Ray.Box.FlatLimit

end
