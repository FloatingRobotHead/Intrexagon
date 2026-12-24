module

public import PairAvoid
public import GridSlices
public import Tame.Obstruction
public import Tame.LineList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

theorem disconnected_clocks (hs : w < 1/2) {S : Set (FrameBase τ)}
    (small : ∀ j, IsTotallyDisconnected ((fun z => clock w z j) '' S)) :
    IsTotallyDisconnected S := by
  intro T sub con x hx y hy
  apply clock_injective hs
  funext j
  exact small j _ (image_mono sub) (con.image _ (clock_continuous w j).continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem fixed_clock {P : Set Space} (c : IsClosed P) (i : Fin 4)
    {T : Set (FrameBase τ)} (h : ∀ x ∈ T, vertices K w x i ∈ K.activeImage P) :
    IsTotallyDisconnected ((fun z => clock w z i) '' T) := by
  intro U sub
  apply K.activeTimes_totallyDisconnected c U
  intro a ha
  obtain ⟨z,hz,rfl⟩ := sub ha
  rw [← K.curve_mem_activeImage_iff,clock_vertices]
  exact h z hz

theorem irrational_clock {T : Set (FrameBase τ)} (i : Fin 4)
    (h : ∀ x ∈ T, ∀ r : ℚ, clock w x i ≠ (r : ℝ)) :
    IsTotallyDisconnected ((fun z => clock w z i) '' T) := by
  apply isTotallyDisconnected_iff_lt.mpr
  intro a _ b _ ab
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn ab
  refine ⟨r,?_,ar,rb⟩
  rintro ⟨z,hz,e⟩
  exact h z hz r e

end
end Tame.Ray.Box

end
