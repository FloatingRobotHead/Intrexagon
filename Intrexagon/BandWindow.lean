module

public import Intrexagon.ChooseBand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {ι : Type*} {U V T B D E : Set Z} {u : Z} {s : Set (Set Z)} {S : ι → Set (Set Z)}
  {G : Z ≃ₜ Z}

theorem Window.tight (w : Window U (closure U) T B D u)
    (ce : IsClosed E) (avoid : Disjoint E U) (c : IsConnected (E ∪ Dᶜ))
    (r : (E ∩ closure U) ∩ D ⊆ T) : ∃ G, Patch E (closure U) B D G := by
  obtain ⟨S,h,p,q,b⟩ := w.gate
  have s : S ⊆ D \ E := fun _ m =>
    ⟨(p m).1,disjoint_left.mp avoid.symm (p m).2⟩
  exact chosen_patch w.cx ce c w.bd w.out w.op h s q w.compact w.conn w.nb b
    (disjoint_left.mpr fun _ k m => disjoint_left.mp w.clean k
      (r ⟨m,(b (w.compact.isClosed.frontier_subset k)).1⟩))

theorem free_window (p : s.Finite) (n : s.Nonempty)
    (a : ∀ U ∈ s, ∃ i, U ∈ S i)
    (b : ∀ i, (S i).Finite)
    (c : ∀ i, ∀ V ∈ S i, Side V u ∧ opposite V ∈ s)
    (t0 : Graph.Thin T)
    (d : ∀ i, (S i).Nonempty → ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ S i)) :
    ∃ i, (S i).Nonempty ∧ ∀ ρ > 0, ∃ B,
      Window (⋃₀ S i) (closure (⋃₀ S i)) T B (ball u ρ) u := by
  obtain ⟨i,U,_,x,e⟩ := choose_free p n a b c d
  exact ⟨i,⟨_,x⟩,fun _ h => e.port.disk isClosed_closure subset_closure t0 h⟩

theorem Patch.fewer {X : Set Z} (m : Patch E X B D G) : G '' E ∩ X ⊆ (E ∩ X) \ B := by
  rintro _ ⟨⟨x,h,rfl⟩,q⟩
  obtain ⟨e,n,r⟩ := m.unchanged h q
  rw [e]
  exact ⟨⟨h,r⟩,n⟩

end
end Tame.Engulf

end
