module

public import Intrexagon.MatchShell

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r ε δ : ℝ}
  {A B I O L P : Set Sphere} {M : Set R3} {d e : Plane → R3} {w g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {ρ : R3 → ℝ} {C : Set R3}

def Thin (ε : ℝ) (g : R3 → Sphere) :=
  ∀ t ∈ spanI, ∀ s ∈ spanI, dist (g (ax t)) (g (ax s)) < ε / 3

theorem thin_width (p : Model g) (v : 0 < ε) (t : Thin ε g) :
    ∃ r > 0, ∀ ρ C, Radius ρ C r → Tiny ε ((g ∘ shrink ρ) '' box) := by
  obtain ⟨δ,q,k⟩ := Metric.uniformContinuousOn_iff.mp
    (box_compact.uniformContinuousOn_of_continuous p.cont) (ε/3) (by positivity)
  refine ⟨δ/2,half_pos q,fun ρ C h => ?_⟩
  have a {x} (m : x ∈ box) : (shrink ρ x).1 ∈ spanI := (box_iff.mp (h.maps m)).1
  have b {x} (m : x ∈ box) :
      dist (g (shrink ρ x)) (g (ax (shrink ρ x).1)) < ε/3 := by
    refine k _ (h.maps m) _ (ax_mem (a m)) ?_
    simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,ax,
      sub_self,sub_zero,norm_zero]
    exact max_lt q ((h.thin m).trans_lt (half_lt_self q))
  rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩
  have l := dist_triangle (g (shrink ρ x)) (g (ax (shrink ρ x).1)) (g (shrink ρ y))
  have r := dist_triangle_right (g (ax (shrink ρ x).1)) (g (shrink ρ y)) (g (ax (shrink ρ y).1))
  simp only [comp_apply]
  linarith [b i,b j,t _ (a i) _ (a j)]

abbrev read (g : R3 → Sphere) (h : Sphere → Sphere) := invFunOn g cube ∘ h

theorem Frame.reads (p : Frame K H S I O a b g h) : Fit (read g h) (surface S) cube :=
  ((on_boundary p.model).inverse cube_compact).comp p.border

theorem Frame.decode (p : Frame K H S I O a b g h) {x} (i : x ∈ surface S) :
    g (read g h x) = h x := (on_boundary p.model).right (p.border.maps i)

theorem Frame.minus (p : Frame K H S I O a b g h) : read g h (onK K a) = ax (-1) := by
  rw [read,comp_apply,p.left]
  exact (on_boundary p.model).left Matching.minus

theorem Frame.plus (p : Frame K H S I O a b g h) : read g h (onK K b) = ax 1 := by
  rw [read,comp_apply,p.right]
  exact (on_boundary p.model).left Matching.plus

theorem Frame.near (p : Frame K H S I O a b g h) (i : 0 < r)
    {x} (m : x ∈ surface S) (v : (read g h x).2 = 0) :
    ∃ A ∈ 𝓝 x, ∀ y ∈ A ∩ surface S, ‖(read g h y).2‖ ≤ r := by
  have j := p.reads.cont.snd.norm x m
  have u : ‖(read g h x).2‖ < r := by rw [v,norm_zero]; exact i
  obtain ⟨A,q,l⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (j (gt_mem_nhds u))
  exact ⟨A,q,fun _ h => le_of_lt (l h)⟩

theorem endpoints (q : Trim K J S I O L P a b d e M) :
    onK K a ∈ caps J d e ∧ onK K b ∈ caps J d e :=
  ⟨q.both.subset ⟨q.old.first,q.small.first⟩,q.both.subset ⟨q.old.last,q.small.last⟩⟩

theorem Frame.slim (p : Frame K H S I O a b g h) (c : ∀ t, View.BoxAt K t)
    (v : 0 < ε) (s : Short K a b ε) (l : Thin ε g) :
    ∃ J L P d e M, Trim K J S I O L P a b d e M ∧ Tiny ε (closure L) ∧
      ∃ ρ r, Radius ρ (read g h '' caps J d e) r ∧ Tiny ε ((g ∘ shrink ρ) '' box) := by
  obtain ⟨r,a₀,u⟩ := thin_width p.model v l
  obtain ⟨A,i,m⟩ := p.near a₀ p.cell.first (by rw [p.minus]; rfl)
  obtain ⟨B,j,n⟩ := p.near a₀ p.cell.last (by rw [p.plus]; rfl)
  obtain ⟨x,w,t,u₀,t₀,t₁,y,z,b⟩ := s
  obtain ⟨J,L,P,d,e,M,q,_,_,z₁,z₂,g₀⟩ :=
    p.cell.trim_fixed c (View.links_fence p.cell.links) isOpen_ball z i j
  have k : IsClosed (caps J d e) := (pane_closed J q.cut.new.left).union (pane_closed J q.cut.new.right)
  have a := (k.isCompact.image_of_continuousOn (p.reads.cont.mono q.on_surface)).isClosed
  obtain ⟨ρ,D⟩ := radius a₀ a ⟨_,(endpoints q).1,p.minus⟩ ⟨_,(endpoints q).2,p.plus⟩ (by
    rintro _ ⟨y,h,rfl⟩
    exact h.elim (fun t => m _ ⟨z₁ t,q.on_surface h⟩) (fun t => n _ ⟨z₂ t,q.on_surface h⟩))
  exact ⟨J,L,P,d,e,M,q,Short.tiny q u₀ t₀ t₁ y g₀ b,ρ,r,D,u ρ _ D⟩

end
end Tame.Matching

end
