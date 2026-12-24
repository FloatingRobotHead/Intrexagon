module

public import Intrexagon.AngularInterpolation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D V : Set ℝ} {T : Pt}
  {C U : Set Pt}
open Graph
variable {g : ℝ → ℝ} {m : ℝ} {S T' : Set ℝ}

def Ordered (J : Camera) (K : Knot) (t p i j : ℝ) (g : ℝ → ℝ) :=
  (reciprocal J K t p i < reciprocal J K t p j ∧ ConvexNear g (proj J K t p).1) ∨
  (reciprocal J K t p j < reciprocal J K t p i ∧ ConvexNear (-g) (proj J K t p).1)

theorem ConvexNear.cancel (n : 0 < a) (h : ConvexNear (fun x => a*g x) p) :
    ConvexNear g p := by
  obtain ⟨l,r,m,c⟩ := h
  refine ⟨l,r,m,?_⟩
  simpa only [smul_eq_mul,inv_mul_cancel_left₀ n.ne'] using c.smul (inv_nonneg.mpr n.le)

theorem Lens.order (l : Lens J K t p D g) (h : LimitTest J K t p i j D 1)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (fi : front J K p i) (fj : front J K p j) (lt : alt J K p i < alt J K p j)
    (on : (∀ᶠ u in 𝓝 i, g (proj J K t u).1 = (proj J K t u).2) ∨
      (∀ᶠ u in 𝓝 j, g (proj J K t u).1 = (proj J K t u).2)) :
    Ordered J K t p i j g := by
  have ne := (factor_lt l.neg fi fj lt).ne'
  have q : ConvexNear (fun x => (reciprocal J K t p j - reciprocal J K t p i)*g x)
      (proj J K t p).1 := by
    rcases on with u|u
    · simpa only [one_mul] using l.convex h si sj fi fj ne u
    simpa only [neg_one_mul,mul_neg,← neg_mul,neg_sub] using
      l.convex h.swap sj si fj fi ne.symm u
  have e : reciprocal J K t p i ≠ reciprocal J K t p j := inv_injective.ne ne
  rcases e.lt_or_gt with d|d
  · exact Or.inl ⟨d,q.cancel (sub_pos.mpr d)⟩
  refine Or.inr ⟨d,ConvexNear.cancel (sub_pos.mpr d) ?_⟩
  simpa only [Pi.neg_apply,mul_neg,← neg_mul,neg_sub] using q

theorem Persistent.sides (h : Persistent (look J a b) K t p i j D m S T')
    (l : GraphAt C (proj J K t p) a b g) (c : Coverage J K t p D C)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j) (d : Level.Bond J K p i j) :
    SignedSide (look J a b) K t p i g 1 ∧ SignedSide (look J a b) K t p j g (-1) ∧
    (OnCone J K t C i ∨ OnCone J K t C j → Ordered (look J a b) K t p i j g) := by
  have u := (same_look a l.nz).mpr si
  have v := (same_look a l.nz).mpr sj
  have k := l.lens c
  exact ⟨(h.test.signs k d.low (Or.inr v)).self_of_nhds u,
    (h.test.swap.signs k d.high (Or.inr u)).self_of_nhds v,
    fun on => k.order h.test u v d.low d.high d.lt
      (on.imp (l.on_cone si).mp (l.on_cone sj).mp)⟩

theorem weak_order (s : Selected J K t D C p)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (d : Level.Bond J K p i j) (w : ¬ OrdinaryFull J K p i j)
    (on : OnCone J K t C i ∨ OnCone J K t C j) :
    ∃ (a b : ℚ) (m : ℝ) (S T : Set ℝ) (g : ℝ → ℝ),
      Persistent (look J a b) K t p i j D m S T ∧ GraphAt C (proj J K t p) a b g ∧
      SignedSide (look J a b) K t p i g 1 ∧ SignedSide (look J a b) K t p j g (-1) ∧
      Ordered (look J a b) K t p i j g := by
  obtain ⟨a,b,m,U,V,n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,l⟩ := h.graph n s.cover (Or.inr si) (Or.inr sj) (s.broad a b n)
  obtain ⟨x,y,z⟩ := h.sides l s.cover si sj d
  exact ⟨a,b,m,U,V,g,h,l,x,y,z on⟩

end
end Tame.Angle

end
