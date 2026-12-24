module

public import Intrexagon.Relations
public import Tame.Cyclic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {v : Fin 6 → Space} {K : Knot}

def affineRow (p : Space) : Row := ![1,p 0,p 1,p 2]
def ordinary (v : Fin 6 → Space) : Rows := affineRow ∘ v

def shift (v : Fin 6 → Space) (k : Fin 6) : Fin 6 → Space := fun i => v (i+k)
def Certified (v : Fin 6 → Space) : Prop :=
  Test (ordinary v) ∨ Test (ordinary (shift v 1))

def HasCertificate (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ Certified (K.curve ∘ t)

theorem cont_affine : Continuous affineRow := by
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨continuous_const (y := (1 : ℝ)), (EuclideanSpace.proj 0).continuous,
    (EuclideanSpace.proj 1).continuous, (EuclideanSpace.proj 2).continuous⟩

theorem cont_ordinary : Continuous ordinary := by
  apply continuous_pi
  intro i
  exact cont_affine.comp (continuous_apply i)

theorem cont_shift (k : Fin 6) : Continuous (fun v => ordinary (shift v k)) :=
  cont_ordinary.comp (continuous_pi fun i => continuous_apply (i+k))

theorem Certified.stable (h : Certified v) : ∀ᶠ w in 𝓝 v, Certified w := by
  rcases h with h | h
  · exact ((cont_ordinary.tendsto v).eventually h.stable).mono (fun _ hw => Or.inl hw)
  · exact (((cont_shift 1).tendsto v).eventually h.stable).mono (fun _ hw => Or.inr hw)

end
end Tame.Minor

end
