module

public import Intrexagon.LiftPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support
open scoped NNReal
noncomputable section

variable {J : Camera} {K : Knot} {p : ℝ} {S T : Set ℝ} {M : ℝ≥0}
  {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def BoundOn (J : Camera) (K : Knot) (p : ℝ) (M : ℝ≥0) (S T : Set ℝ) :=
  ∀ i ∈ S, ∀ j ∈ T, ConeBound J K p M i j

def Avoids (J : Camera) (K : Knot) (p : ℝ) (S : Set ℝ) :=
  ∀ m d : ℝ, {z | normal J m d z = normal J m d (K.curve p)} ∈ planes K →
    ∀ i ∈ S, normal J m d (K.curve i) ≠ normal J m d (K.curve p)

theorem Patch.no_interval (h : Patch J K (ξ r) M S T) (a : Faithful J)
    (s : TwoSecants (K.curve ∘ ξ) r) (c : Continuous ξ)
    (keep : ∀ᶠ q in 𝓝 r, BoundOn J K (ξ q) M S T)
    (avoid : Avoids J K (ξ r) S)
    {u w : ℝ} (uw : u < w) (iv : Icc u w ⊆ Prod.fst '' common J K (ξ r) S T) : False := by
  obtain ⟨g,l,lift⟩ := h.graph
  obtain ⟨A,B,C,nz,op⟩ := lift.opposed (M := M) c s a
    (keep.mono fun _ z i mi j mj => z _ mi.1.1 _ mj.1.2)
  have hit : Icc u w ⊆ abscissa J K (ξ r) '' pairs J K (ξ r) S T := by
    intro y m
    obtain ⟨_,⟨q,mq,rfl⟩,rfl⟩ := iv m
    exact ⟨q,mq,rfl⟩
  obtain ⟨b,d,m,y,ub,bd,dw,seg⟩ := op.segment h.compact h.cont.fst l uw hit nz
  have line (x) (mx : x ∈ Icc b d) : (x,m*x+y) ∈ common J K (ξ r) S T := by
    have gy := seg x mx
    obtain ⟨q,mq,rfl⟩ := hit ⟨ub.le.trans mx.1,mx.2.trans dw.le⟩
    exact ⟨q,mq,by dsimp only; rw [lift.first q mq,gy]⟩
  obtain ⟨plane,i,mi,eq⟩ := h.listed a bd line
  exact avoid m y plane i mi eq

theorem Patch.disconnected (h : Patch J K (ξ r) M S T) (a : Faithful J)
    (s : TwoSecants (K.curve ∘ ξ) r) (c : Continuous ξ)
    (keep : ∀ᶠ q in 𝓝 r, BoundOn J K (ξ q) M S T)
    (avoid : Avoids J K (ξ r) S) : IsTotallyDisconnected (common J K (ξ r) S T) := by
  intro D b conn
  have no (x) (mx : x ∈ D) (y) (my : y ∈ D) : y.1 ≤ x.1 := by
    by_contra! xy
    have o := (conn.image Prod.fst continuous_fst.continuousOn).ordConnected
    exact h.no_interval a s c keep avoid xy
      ((o.out (mem_image_of_mem _ mx) (mem_image_of_mem _ my)).trans (image_mono b))
  intro x mx y my
  have ex := (no y my x mx).antisymm (no x mx y my)
  have e := h.lip (b mx) (b my)
  rw [ex,dist_self,mul_zero] at e
  exact Prod.ext ex (dist_le_zero.mp e)

end
end Tame.Graph

end
