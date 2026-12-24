module

public import Intrexagon.ChartCriterion
public import Intrexagon.PlanarViews

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def Configured (J : Camera) (K : Knot) (p t : ℝ) :=
  t ∈ bothSet (signal J K p) ∧
    MateReturns J K p t (planeSites J K p t).1 (planeSites J K p t).2

variable {J : Camera} {K : Knot} {p t : ℝ} {C : Set ℝ}

theorem Family.obtain_generic (a : Family J K t C) {P : ℝ → Prop}
    (g : ∀ᶠ q : C in residual C, Chosen J K q t → P q) :
    ∃ p ∈ C, Chosen J K p t ∧ P p := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp a.cp
  have op : IsOpen {q : C | 0 < J.L (ray K q t)} := isOpen_lt continuous_const
    (J.L.continuous.comp (continuous_const.sub (K.continuous.comp continuous_subtype_val)))
  obtain ⟨p,pc,h⟩ := a.good
  obtain ⟨q,f,b,c⟩ := (dense_of_mem_residual (a.selected.and g)).inter_open_nonempty _ op
    ⟨⟨p,pc⟩,h⟩
  exact ⟨q,q.property,b f,c (b f)⟩

theorem Configured.finish (a : Configured J K p t) (v : Chosen J K p t)
    (absent : ¬ Minor.HasCertificate K) :
    (∃ L : View.Form, View.Separates K t L) ∧ View.Returns K t p :=
  a.2.finish v.clean v.rev v.faithful v.mark v.tp v.pt absent a.1

end
end Tame.Level

end
