module

public import MarkerPair
public import MarkerNeighborhood
public import PentagonLate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology
noncomputable section

def PairSigns (b : Bool) (h : ℝ → ℝ) (d : ℝ) (i j : Fin 5) (p : Fin 5 → ℝ) : Prop :=
  ∀ v : Fin 5 → ℝ, v i = p i → v j = p j → TestSigns b h d v

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d m : ℝ} {p : Fin 5 → ℝ} {b : Bool} {i j : Fin 5}

theorem Approximable.test (ap : Approximable K H d (K.curve m) p i j)
    (ord : Inserted b m p) (above : d < H (K.curve m))
    (signs : PairSigns b (fun x => H (K.curve x)) d i j p) :
    Minor.HasCertificate K := by
  obtain ⟨v,hv,hi,hj,plane,pent⟩ := ap {v | Inserted b m v} ord.stable
  exact pent.trefoil hv plane above (signs v hi hj)

theorem Approximable.late_test (ap : Approximable K H d (K.curve m) p i j)
    (ord : Inserted b m p) (above : d < H (K.curve m))
    {s : ℕ → Fin 5 → ℝ} (conv : Tendsto s atTop (𝓝 p))
    (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d)
    (signs : ∃ᶠ n in atTop, PairSigns b (fun x => H (K.curve x)) d i j (s n)) :
    Minor.HasCertificate K := by
  have ready := ap.late conv above.ne' pi pj {v | Inserted b m v} ord.stable
  obtain ⟨n,pass,v,hv,hi,hj,plane,pent⟩ := (signs.and_eventually ready).exists
  exact pent.trefoil hv plane above (pass v hi hj)

end
end Tame.Triangle

end
