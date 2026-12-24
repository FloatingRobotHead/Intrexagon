module

public import Intrexagon.MadeLift
public import Intrexagon.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Topology Metric Filter Turn
noncomputable section

theorem off_column {D : Set Strip} (o : IsOpen D) (m : D.Nonempty) (u : Z) :
    ∃ x ∈ D, x.2 ≠ u := by
  have a := isOpenMap_snd D o
  obtain ⟨x,d⟩ := m
  by_cases e : x.2 = u
  · have v : Prod.snd '' D ∈ 𝓝[≠] u :=
      mem_nhdsWithin_of_mem_nhds (a.mem_nhds ⟨x,d,e⟩)
    obtain ⟨_,⟨y,b,rfl⟩,p⟩ := ((eventually_mem_set.mpr v).and
      (eventually_mem_nhdsWithin (s:={u}ᶜ) (a:=u))).exists
    exact ⟨y,b,p⟩
  exact ⟨x,d,e⟩

end
end Tame.Stack

end
