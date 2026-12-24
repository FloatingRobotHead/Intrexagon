module
public import OrientedNormal

@[expose] public section
namespace WeakSakuma.Position
noncomputable section
variable {V : Type} [Fintype V] (u : Orientation V) (v : V → R3)
    (S T : Finset V) (x y : (V → ℝ) × (V → ℝ))

def pairSign :=
  vol (normalAt u v S) (normalAt u v T)
    (combine v y.1 - combine v x.1)

theorem pairSign_neg : pairSign u v S T y x = -pairSign u v S T x y := by
  unfold pairSign
  rw [vol_cycle,vol_cycle,vol_rev,vol_cycle]

theorem pairSign_swap (hx : combine v x.1 = combine v x.2) (hy : combine v y.1 = combine v y.2) :
    pairSign u v T S x.swap y.swap = -pairSign u v S T x y := by
  change vol (normalAt u v T) (normalAt u v S)
    (combine v y.2 - combine v x.2) = _
  rw [← hy,← hx,pairSign,vol_cycle,vol_cycle,vol_axes,← cross_anticomm,dotProduct_neg,← vol_axes,vol_cycle]

end
end WeakSakuma.Position
end
