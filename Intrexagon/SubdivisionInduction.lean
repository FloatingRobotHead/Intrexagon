module

public import Intrexagon.SubdivisionStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S D W : Set Space} {a b u v t l r : ℝ}
  {I O B L R P Q : Set Sphere} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {Z : Set R3} {h k i j : Plane → R3} {x : R3} {ε δ : ℝ}
attribute [local instance] Double.metric

theorem prepare (p : ∀ t, BoxAt K t) (n : ℕ) (s : Cell K H S I O a b)
    (w : Fence K W) (q : ∀ u v, a ≤ u → u < v → v ≤ b → v-u < δ → Short K u v ε)
    (z : (2/3:ℝ)^n * (b-a) < δ) :
    Prepared K H S I O a b ε W := by
  induction n generalizing W S H I O a b with
  | zero =>
    rw [pow_zero,one_mul] at z
    exact (q a b le_rfl s.lt le_rfl z).prepared s p w
  | succ n ih =>
    obtain ⟨t,h,J,d,e,f,L,P,R,Q,c,i,j,k,l,r,_⟩ := s.divide_fixed p w
      (l := (2*a+b)/3) (r := (a+2*b)/3) (by linarith [s.lt])
      (by linarith [s.lt]) (by linarith [s.lt])
    rw [pow_succ,mul_assoc] at z
    have bounds (x : ℝ) (h : x ≤ (2/3)*(b-a)) : (2/3:ℝ)^n * x < δ :=
      (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt z
    have base := (links_fence s.links).join w
    obtain ⟨J₁,D,m,u,F,g,left⟩ := ih l ((links_fence r.links).join base)
      (fun u v a b c => q u v a b (c.trans r.lt.le)) (bounds _ (by linarith [h.2]))
    have er := u.mono (show Piece J f e ⊆ _ from subset_union_left.trans subset_union_right)
    obtain ⟨J₂,E,n₁,v,Z,b₀,right⟩ := ih (r.rechart m er) F
      (fun u v a b c => q u v (l.lt.le.trans a) b c) (bounds _ (by linarith [h.1]))
    have a₀ : S ∪ W ⊆ Piece J f d ∪ (Piece J f e ∪ (S ∪ W)) :=
      subset_union_right.trans subset_union_right
    have sub : D ⊆ E := subset_union_right.trans b₀
    have D₀ := (a₀.trans g).trans sub
    have E₀ : EqOn J₂ J₁ D := v.mono subset_union_right
    refine ⟨J₂,E,n₁,((E₀.mono (a₀.trans g)).trans (u.mono a₀)).trans (i.union j),Z,D₀,?_⟩
    intro G made eq
    have l₀ := (eq.mono sub).trans E₀
    have B := (l₀.mono g).trans u
    exact anchored c k l r made (B.mono (subset_union_left.trans a₀))
      (B.mono subset_union_left) (B.mono (subset_union_left.trans subset_union_right))
      (left G made l₀) (right G made eq)

theorem Cell.prepared (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t) (z : 0 < ε)
    (f : Fence K W) : Prepared K H S I O a b ε W := by
  obtain ⟨δ,h,q⟩ := short_range K a b z
  obtain ⟨n,j⟩ := exists_pow_lt_of_lt_one (div_pos h (sub_pos.mpr s.lt))
    (by norm_num : (2/3:ℝ) < 1)
  exact prepare p n s f q ((lt_div_iff₀ (sub_pos.mpr s.lt)).mp j)

end
end Tame.Subdivision

end
