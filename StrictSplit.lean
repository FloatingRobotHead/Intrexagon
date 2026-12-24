module

public import OpenPairsResolved
public import IntervalSquares

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Tame.Model Set Metric Box Filter Topology
noncomputable section
variable {τ ρ σ w : ℝ}

def StrictAt (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (c η p μ : ℝ)
    (κ : Time) (E : Errors τ) (z : TestPoint τ) : Prop :=
  let x := z.1
  let A := first K x.1
  let U := travel K (x.1,offset hw hs x false)
  let W := second K x.1
  let Z := tip K x.1 (offset hw hs x true)
  let r := z.2.2.2.1
  let s := z.2.2.2.2
  dist (sample c A U W Z (1-κ.val) 1 r p μ (E false x r)) (secant K x.1 r) < η ∧
  dist (sample c A U W Z κ.val (-1) s p μ (E true x s)) (secant K x.1 s) < η

variable {K : Knot} {hw : 0 < w} {hs : w < 1/2} {c η p μ : ℝ} {κ : Time}
    {E : Errors τ} {z : TestPoint τ}

private theorem eventually_station (ht : 0 < τ) (hc : 0 < c) (he : 0 < η)
    (ce : ∀ i, Continuous (E i).uncurry) (i : Bool) (r : TestPoint τ → ℝ)
    (hr : Continuous r)
    (clear : 2*c < ahead (first K z.1.1) (travel K (z.1.1,offset hw hs z.1 false))
      (second K z.1.1) (direction K z.1.1) (leanU κ i))
    (near : dist (sample c (first K z.1.1) (travel K (z.1.1,offset hw hs z.1 false))
      (second K z.1.1) (tip K z.1.1 (offset hw hs z.1 true))
      (leanU κ i) (side i) (r z) p μ (E i z.1 (r z))) (secant K z.1.1 (r z)) < η) :
    ∀ᶠ y in 𝓝 z, pair K hw hs c η p μ κ E i y.1 (r y) =
      evalFrame (vertices K w y.1) p (nominal c μ κ i (vertices K w y.1) (r y) + E i y.1 (r y)) := by
  have v (j : Fin 4) : Continuous (fun y : TestPoint τ => vertices K w y.1 j) :=
    (continuous_apply j).comp ((vertices_continuous K w).comp continuous_fst)
  have d : Continuous (fun y : TestPoint τ => direction K y.1.1) :=
    (((v 2).sub (v 0)).norm.inv₀ fun y => norm_ne_zero_iff.mpr
      (secant_nonzero K ht y.1.1)).smul ((v 2).sub (v 0))
  have ca := ahead_cont (v 0) (v 1) (v 2) d (continuous_const (y := leanU κ i))
  have cv := sample_cont hc (v 0) (v 1) (v 2) (v 3)
    (continuous_const (y := leanU κ i)) (continuous_const (y := side i)) hr
    (continuous_const (y := p)) (continuous_const (y := μ))
    ((ce i).comp (continuous_fst.prodMk hr))
  have cd := cv.dist ((secant_continuous K ht).comp (continuous_fst.fst.prodMk hr))
  filter_upwards [continuousAt_const.eventually_lt (ca.continuousAt (x := z)) clear,
    (cd.tendsto z).eventually_lt_const near] with y hy hy'
  unfold pair
  refine (exact_change hc he hy.le hy'.le).trans ?_
  cases i
  · simp only [sample, leanU, side, Bool.false_eq_true, ↓reduceIte, model_red]
    rfl
  · simp only [sample, leanU, side, ↓reduceIte, model_blue]
    rfl

theorem StrictAt.eventually_pair (h : StrictAt K hw hs c η p μ κ E z)
    (ht : 0 < τ) (hc : 0 < c) (he : 0 < η) (ce : ∀ i, Continuous (E i).uncurry)
    (R : Realized K hw hs σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :
    ∀ᶠ y in 𝓝 z,
      pair K hw hs c η p μ κ E false y.1 y.2.2.2.1 =
        evalFrame (vertices K w y.1) p
          (nominal c μ κ false (vertices K w y.1) y.2.2.2.1 + E false y.1 y.2.2.2.1) ∧
      pair K hw hs c η p μ κ E true y.1 y.2.2.2.2 =
        evalFrame (vertices K w y.1) p
          (nominal c μ κ true (vertices K w y.1) y.2.2.2.2 + E true y.1 y.2.2.2.2) :=
  (eventually_station (z := z) (κ := κ) (p := p) (μ := μ) ht hc he ce false
    (fun y => y.2.2.2.1) continuous_snd.snd.snd.fst R.clearRed h.1).and
  (eventually_station (z := z) (κ := κ) (p := p) (μ := μ) ht hc he ce true
    (fun y => y.2.2.2.2) continuous_snd.snd.snd.snd R.clearBlue h.2)

end
end Tame.Ray.Split

end
