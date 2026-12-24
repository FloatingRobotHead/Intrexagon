module

public import ConeChart
public import Retrim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section

theorem chart_retrim {K : Knot} {τ w v σ c p μ ρ δ lo H : ℝ}
    {κ : Time} {E E' : Errors τ} {C C' : Bool → FrameBase τ → ℝ} {l : PairLevel}
    {hw : 0 < w} {hs : w < 1/2} {hv : 0 < v} {ht' : v < 1/2} {ht : 0 < τ}
    {hc : 0 < c} {he : 0 < δ} {ce : ∀ i, Continuous (E i).uncurry}
    {ce' : ∀ i, Continuous (E' i).uncurry} {cc : ∀ i, Continuous (C i)}
    {cc' : ∀ i, Continuous (C' i)}
    (cap : Captures K τ lo H w) (hl : l ∈ levelsIn lo H)
    (bc : ∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap v x i = gap w y i) → ∀ i, C i x = C' i y)
    (ee : ∀ i x r, E i x r = E' i (retrim hs v x) r) :
    Nonempty (Chart (K := K)
      ⟨τ,v,ρ,σ,c,δ,p,μ,κ,hv,ht',ht,hc,he,E,ce,C,cc,l⟩
      ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hs,ht,hc,he,E',ce',C',cc',l⟩) := by
  let D : ConeTest K := ⟨τ,v,ρ,σ,c,δ,p,μ,κ,hv,ht',ht,hc,he,E,ce,C,cc,l⟩
  let R : ConeTest K := ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hs,ht,hc,he,E',ce',C',cc',l⟩
  let f (z : TestPoint τ) := (retrim hs v z.1,z.2)
  have cf : Continuous f :=
    ((retrim_continuous hs v).comp continuous_fst).prodMk continuous_snd
  refine ⟨f,cf,?_⟩
  rintro F z t ⟨levels,gaps,apart,hr,hS,red,blue,pr,ps⟩
  have mem (i) : gap v z.1 i ∈ Icc w (1-w) := by
    apply cap hv ht' z.1 i _ (bc i z.1)
    rw [levels i]
    exact hl i
  have sc (i) := compat z.1 (retrim hs v z.1) rfl (fun j => (retrim_gap hs mem j).symm) i
  refine ⟨?_,retrim_vertices K hs mem⟩
  have off (i) : offset hw hs (retrim hs v z.1) i = offset hv ht' z.1 i :=
    Subtype.ext (retrim_gap hs mem i)
  have same (i r) : R.moved F t i (f z).1 r = D.moved F t i z.1 r := by
    simp only [moved,R,D,f,pair]
    rw [off,off,← ee,retrim_vertices K hs mem]
    rfl
  refine ⟨?_,gaps,apart,hr,hS,(same false _).trans red,(same true _).trans blue,pr,ps⟩
  intro i
  exact (congrArg₂ (· * ·) (retrim_growth K hw hs hv ht' mem i) (sc i).symm).trans (levels i)

end
end Tame.Ray.Box.ConeTest

end
