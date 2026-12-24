module

public import Intrexagon.LayerTrim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S D : Set Space} {a b u t l r : ℝ}
  {I O L P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly WeakSakuma.Radial
variable {m : ℤ} {s : ℝ} {R Z : Domain → Sphere} {x : Sphere}

variable {E : Sphere ≃ₜ World} {F : Domain → R3}
  {Y : Type} [TopologicalSpace Y] [Nonempty Y]
  {U' V' W' : Set Y} {h : Sphere → Y} {g : Y × ℝ → Y}

namespace Trim
variable (q : Trim K H S I O L P a b d e M)
include q

theorem prescribed (p : Solid H R L O d e s) (r : InSpace R E F) (D : SlopeSquare F m)
    (b : Between U' V' W' g) (j : Fit h (surface S) U')
    (u : ∀ x ∈ surface S, x ∈ caps H d e ↔ h x ∈ V') :
    ∃ J, Fit J (closure I \ L) W' ∧ EqOn J h (surface S) ∧
      Fit J (surface (reduced H d e M)) V' := by
  obtain ⟨Z,ex⟩ := r.exterior (r.lining q p) D
  obtain ⟨f,t⟩ := q.between p ex
  obtain ⟨J,k,l,y,_⟩ := t.extend q.old.split.closed.isCompact b j (fun x i =>
    (show x ∈ surface (reduced H d e M) ↔ x ∈ caps H d e by
      rw [← q.both,mem_inter_iff,and_iff_right i]).trans (u _ i))
  exact ⟨J,k,l,y⟩

end Trim
end
end Tame.Subdivision

end
