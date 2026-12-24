module

public import SweepFlatSample
public import MixedMarker
public import ArcLimit
public import NegativeStation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.shrinking_signs (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (lim : K.curve (u 1) ∈ A.J) :
    ∀ᶠ i in atTop, K.curve (v i 1) ∈ A.J →
      ∀ q ∈ uIcc (u 1) (v i 1), ∀ f ∈ uIcc (u 2) (u 3),
      SignedFive K E.H E.d ![v i 0,q,f,v i 4,v i 5] := by
  have head (i) : K.curve (v i 0) ∈ A.I := by rw [c.a]; exact c.anchors _
  have out (i) := A.pin.left.outside A.pin.right mix.distinct (head i)

  have mem : K.curve (v 0 0) ∈ range K.curve := mem_range_self _
  rw [← K.periodic.image_Ioc zero_lt_one (u 1-1),sub_add_cancel] at mem
  obtain ⟨t,⟨lo,le⟩,e⟩ := mem
  have off : K.curve t ∉ A.J := e.symm ▸ out 0
  have turn : u 1 ∈ Ioo t (t+1) :=
    ⟨le.lt_of_ne (fun eq => off (eq.symm ▸ lim)),sub_lt_iff_lt_add.mp lo⟩
  obtain ⟨B,near,order⟩ := c.rear_order
  filter_upwards [order,(tendsto_pi_nhds.mp c.cv 0) near,
    (tendsto_pi_nhds.mp c.cv 1) (isOpen_Ioo.mem_nhds turn)] with i pick mi yi hi q hq f hf
  have hqJ := A.pin.right.in_turn (listed_closed A.pin.listed) off lim hi turn yi q hq
  have fin := c.rear.inside (mem_image_of_mem _ hf)
  have high : Access K E 1 (K.curve (v i 4)) := by
    rw [c.g]
    apply (c.danger _).resolve_left
    rw [← c.q]
    exact fun neg => mix.outside_J neg hi
  have hg : K.curve (v i 4) ∈ A.P := by rw [c.g]; exact (c.on _).2
  exact mix.signed_five (pick _ mi q hq f hf) fin (A.pin.left.on_plane (head i))
    (A.pin.right.on_plane hqJ) hg ((c.t i).symm ▸ c.planeP) ((c.t i).symm ▸ c.pos)
    (Or.inl (out i)) (Or.inr high)

end
end Tame.Ray.Box.Mixed.Sweep

end
