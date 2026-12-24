module

public import Intrexagon.AngularCentral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x z u w r s : ℝ} {D V : Set ℝ} {C U : Set Pt}
open Graph

def WeakWith (J : Camera) (K : Knot) (p i j : ℝ) :=
  (Level.Bond J K p i j ∧ ¬ OrdinaryFull J K p i j) ∨
  (Level.Bond J K p j i ∧ ¬ OrdinaryFull J K p j i)

theorem WeakWith.test (h : WeakWith J K p t j)
    (s : Selected J K t D C p) (z : SameAngle J K t p j) :
    ∃ (a b : ℚ) (σ : ℝ) (g : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧
      GraphAt C (proj J K t p) a b g ∧ LimitTest (look J a b) K t p t j D σ := by
  rcases h with ⟨d,w⟩|⟨d,w⟩
  · obtain ⟨a,b,m,U,V,n,h⟩ := persistent s.regular s.neg d w
    obtain ⟨g,l⟩ := h.graph n s.cover (Or.inl rfl) (Or.inr z) (s.broad a b n)
    exact ⟨a,b,1,g,Or.inl rfl,l,h.test⟩
  obtain ⟨a,b,m,U,V,n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,l⟩ := h.graph n s.cover (Or.inr z) (Or.inl rfl) (s.broad a b n)
  exact ⟨a,b,-1,g,Or.inr rfl,l,h.test.swap⟩

theorem weak_central (s : Selected J K t D C p) (z : SameAngle J K t p j)
    (w : WeakWith J K p t j) :
    Higher J K t p ∧
    ∃ (a b : ℚ) (σ : ℝ) (g : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧
      GraphAt C (proj J K t p) a b g ∧
      StrictNear (fun x => σ*g x) (proj (look J a b) K t p).1 ∧
      SignedSide (look J a b) K t p j g (-σ) ∧
      ∀ᶠ i in 𝓝 t, SameAngle J K t p i → SignedSide (look J a b) K t p i g σ := by
  obtain ⟨a,b,σ,g,e,h,u⟩ := w.test s z
  have n : σ ≠ 0 := by rcases e with rfl|rfl <;> norm_num
  obtain ⟨r,m,t',j'⟩ := u.central s z h n (w.elim (fun k => k.1.high) (fun k => k.1.low))
  exact ⟨m,a,b,σ,g,e,h,r,t',j'⟩

end
end Tame.Angle

end
