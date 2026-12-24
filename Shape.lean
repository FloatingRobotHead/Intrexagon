module

public import ConeChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section

structure Shape where
  p : ℝ
  μ : ℝ
  κ : Time

def Shape.Safe (q : Shape) (a : ℝ) : Prop :=
  q.p ∈ Ioo 0 a ∧ q.p < 1/2 ∧ 0 < q.μ ∧ 2*q.μ < q.p ∧ q.κ.val ∈ Ioo 0 a ∧ q.κ.val < 1/2

structure Schedule (τ : ℝ) where
  q : PairLevel → Shape
  E : PairLevel → Errors τ
  cp : Continuous (fun l => (q l).p)
  cm : Continuous (fun l => (q l).μ)
  ck : Continuous (fun l => (q l).κ)
  cont : ∀ i, Continuous (fun z : PairLevel × FrameBase τ × ℝ => E z.1 i z.2.1 z.2.2)
  seam : ∀ l i d u, E l i (topEdge d,u) = E l i (bottom d,u)

theorem Schedule.ce {τ : ℝ} (f : Schedule τ) (l : PairLevel) (i : Bool) :
    Continuous (f.E l i).uncurry := (f.cont i).comp (continuous_const.prodMk continuous_id)

namespace ConeTest
variable {K : Knot} (D : ConeTest K)

def vary (f : Schedule D.τ) (l : PairLevel) : ConeTest K :=
  {D with level := l, p := (f.q l).p, μ := (f.q l).μ, κ := (f.q l).κ, E := f.E l, ce := f.ce l}

def sweep (f : Schedule D.τ) (L : Time → PairLevel) : Set StageFrame :=
  {q | q.2 ∈ (D.vary f (L q.1)).B}

end ConeTest
end
end Tame.Ray.Box

end
