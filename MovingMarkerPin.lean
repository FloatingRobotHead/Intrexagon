module

public import LineJoin
public import MarkerIntervals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Realization Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other} (B : c.Lateral)
  {p : Fin 5 → ℝ} {i j k : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}

theorem Lateral.access_closure (free : c.freeLine) {t : ℝ}
    (h : t ∈ closure (interior (K.curve ⁻¹' A.P))) :
    ∃ᶠ s in 𝓝 t, K.curve s ∈ A.P ∧ B.F (K.curve s) ≠ B.d := by
  have cl := closure_minimal (fun _ inside => off_line free.1.2.good inside) isClosed_closure h
  exact B.off_access cl

theorem Lateral.request (free : c.freeLine) (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Pentagon (K.curve ∘ p)) (ord : FiveOrder p)
    (plane : ∀ b, H (K.curve (p b)) = d) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝 (p k), t ∈ closure (interior (K.curve ⁻¹' A.P)) →
    ∀ W ∈ 𝓝 t, ∃ v ∈ U, v i = p i ∧ v j = p j ∧ v k ∈ W ∧
      (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M := by
  obtain ⟨mk⟩ := pen
  obtain ⟨R,bound⟩ := mk.exists_bound
  have ev := B.pinned (B₀ := R) eqn off ⟨mk,bound⟩ ord plane line ij ki kj ac U hu
  filter_upwards [eventually_eventually_nhds.mpr ev] with t et touch W hw
  obtain ⟨s,⟨ins,nz⟩,ready,sw⟩ :=
    ((B.access_closure free touch).and_eventually (et.and (eventually_mem_set.mpr hw))).exists
  obtain ⟨v,vu,vi,vj,vk,pl,strict⟩ := ready ins nz
  exact ⟨v,vu,vi,vj,vk.symm ▸ sw,pl,strict.strict⟩

end
end Tame.Ray.Box.ScaleArray.Cluster

end
