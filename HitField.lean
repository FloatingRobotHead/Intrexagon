module

public import AxisRequest
public import Seamed
public import Tame.TorusLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Split Topology
noncomputable section
variable {K : Knot}

namespace ConeTest
variable (D : ConeTest K)

private theorem identify {x y : FrameBase D.τ}
    (eq : vertices K D.w x = vertices K D.w y) (u : x.1.1.val = y.1.1.val) :
    x = y := by
  rcases le_total x.1.1.val (1/2) with h|h
  · exact Rear.vertices_inj_half K D.ht D.hw D.hs true (x₁ := x) (x₂ := y) h (u.symm.trans_le h) eq
  exact Rear.vertices_inj_half K D.ht D.hw D.hs false (x₁ := x) (x₂ := y) h (h.trans_eq u) eq

theorem eq_of_seam {Y : Type} (f : FrameBase D.τ → Y)
    (seam : ∀ d u, f (topEdge d,u) = f (bottom d,u))
    {x y : FrameBase D.τ} (eq : vertices K D.w x = vertices K D.w y) : f x = f y := by
  have edge {p q : FrameBase D.τ} (ev : vertices K D.w p = vertices K D.w q)
      (le : q.1.1.val + 1 ≤ p.1.1.val) : f p = f q := by
    have first : p.1.1.val = 1 := by linarith only [le,q.1.1.property.1,p.1.1.property.2]
    have last : q.1.1.val = 0 := by linarith only [le,q.1.1.property.1,p.1.1.property.2]
    have et : p = (topEdge p.1.2,p.2) := Prod.ext (Prod.ext (Subtype.ext first) rfl) rfl
    have eb : (bottom p.1.2,p.2) = q := D.identify ((vertices_seam K D.w p.1.2 p.2).symm.trans
      ((congrArg (vertices K D.w) et.symm).trans ev)) last.symm
    exact (congrArg f et).trans ((seam _ _).trans (congrArg f eb))
  rcases lt_or_ge x.1.1.val (y.1.1.val + 1) with h|h
  · rcases lt_or_ge y.1.1.val (x.1.1.val + 1) with r|r
    · exact congrArg f (D.identify eq
        (Rear.within K id strictMono_id (fun _ => rfl) h r (congrFun eq 0)))
    exact (edge eq.symm r).symm
  exact edge eq h

def rayAt (i : Bool) (x : FrameBase D.τ) :=
  pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x

theorem rayAt_vertices (i : Bool)
    (seam : ∀ j d u, D.E j (topEdge d,u) = D.E j (bottom d,u))
    {x y : FrameBase D.τ} (eq : vertices K D.w x = vertices K D.w y) :
    D.rayAt i x = D.rayAt i y := by
  exact D.eq_of_seam _ (pair_periodic K D.hw D.hs D.p D.μ D.κ D.E D.c D.η seam i) eq

theorem on_vertices (F : FrameBase D.τ → ℝ → Space)
    (seam : ∀ d u, F (topEdge d,u) = F (bottom d,u)) (cf : Continuous F.uncurry) :
    ∃ g : FourPoints × ℝ → Space, Continuous g ∧
      ∀ x, ∀ s ∈ Icc 0 (lastStation K), g (vertices K D.w x,s) = F x s := by
  let U := FrameBase D.τ × Station K
  let p : U → FourPoints × ℝ := fun x => (vertices K D.w x.1,x.2.val)
  have cp : Continuous p :=
    ((vertices_continuous K D.w).comp continuous_fst).prodMk continuous_snd.subtype_val
  let f : C(U,Space) := ⟨fun x => F x.1 x.2.val,cf.comp
    (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  have fact : Function.FactorsThrough f p := by
    intro x y e
    have v : vertices K D.w x.1 = vertices K D.w y.1 := congrArg Prod.fst e
    have s : x.2.val = y.2.val := congrArg Prod.snd e
    exact congrFun (D.eq_of_seam F seam v) x.2.val |>.trans (congrArg (F y.1) s)
  let : TietzeExtension.{0,0} Space :=
    .of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  obtain ⟨g,hg⟩ := Diagram.extend_fiber cp f fact
  exact ⟨g,g.continuous,fun x t ht => hg (x,⟨t,ht⟩)⟩

end ConeTest

namespace ScaleArray
open ConeTest
variable {L : Set (Set Space)}

theorem field_on_hits (A : ScaleArray K L) (m n k : ℕ) (mixed : Bool)
    (seam : ∀ i d u, (A.test m n k).E i (topEdge d,u) = (A.test m n k).E i (bottom d,u))
    (f : Space → ℝ) (cf : Continuous f) :
    ∃ g : ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ, Continuous g ∧
      ∀ (z : (A.test m n k).S)
        (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))),
        g (⟨(A.test m n k).base z,inside⟩,(A.test m n k).stationOf mixed z) =
          f (K.curve (A.clock6 z (if mixed then 5 else 2))) := by
  let D := A.test m n k
  obtain ⟨h,ch,eq⟩ := D.on_vertices (D.rayAt mixed)
    (pair_periodic K D.hw D.hs D.p D.μ D.κ D.E D.c D.η seam mixed)
    (pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce mixed)
  refine ⟨fun q => f (h (q.1.val.val,q.2.val)),cf.comp
    (ch.comp (continuous_fst.subtype_val.subtype_val.prodMk continuous_snd.subtype_val)),?_⟩
  intro z inside
  apply congrArg f
  refine (eq z.val.1 _ (D.stationOf mixed z).property).trans ?_
  cases mixed
  · exact z.property.2.2.2.2.2.1
  exact z.property.2.2.2.2.2.2.1

end ScaleArray
end
end Tame.Ray.Box

end
