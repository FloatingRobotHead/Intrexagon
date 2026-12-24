module

public import Intrexagon.TubeFlat
public import Intrexagon.BankOrient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x : R3} {s t : T} {a b : ℝ}
open Banks

theorem core_prod : OpenTube = (univ : Set T) ×ˢ Poly.inner := by
  ext p; simp [OpenTube]

theorem core_closure : closure OpenTube = Tube := by
  rw [core_prod,closure_prod_eq,closure_univ,Poly.inner,closure_ball _ one_ne_zero]
  ext p; simp [Tube]

theorem core_connected : IsConnected OpenTube := by
  refine ⟨⟨(0,0),by simp [OpenTube]⟩,?_⟩
  rw [core_prod]
  exact isPreconnected_univ.prod (convex_ball _ _).isPreconnected

theorem tube_union : OpenTube ∪ skin = Tube := by
  ext x; exact (le_iff_lt_or_eq (a:=‖x.2‖) (b:=1)).symm

theorem Lining.closure_eq (p : Lining F) : closure (F '' OpenTube) = F '' Tube := by
  refine Subset.antisymm (closure_minimal (image_mono open_tube)
    (compact_tube.image_of_continuousOn p.cont).isClosed) ?_
  have h := p.cont
  rw [← core_closure] at h ⊢
  exact h.image_closure

theorem Lining.split (p : Lining F) : Split (F '' skin) (F '' OpenTube) (F '' Tube)ᶜ := by
  have c : IsConnected (F '' skin) := by
    rw [← angles_range]
    exact isConnected_range p.param.continuous
  have q := p.flat.separating (skin_compact.image_of_continuousOn (p.cont.mono skin_tube)).isClosed
  obtain ⟨f,j⟩ := q.global
  have t := Banks.separate c j q.two
  have n : Disjoint (F '' OpenTube) (F '' skin) := by
    rw [disjoint_iff_inter_eq_empty, ← p.inj.image_inter open_tube skin_tube]
    exact image_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr
      fun _ i k => (show ‖_‖ < 1 from i).ne k))
  rw [← p.closure_eq]
  exact t.choose_side p.opened (core_connected.image _ (p.cont.mono open_tube))
    (by rw [p.closure_eq,← image_union,tube_union]) n

theorem Lining.layer (p : Lining F) :
    ∃ f : R3 → ℝ, (∀ x, Sides.Signed (F '' skin) f x) ∧
    (∀ x, f x < 0 ↔ x ∈ F '' OpenTube) ∧ ∃ A : Coat.Layer f, Coat.Full A (angles F) := by
  obtain ⟨f,s,g,h⟩ := p.split.swap.sign
  refine ⟨f,s,?_,Coat.exist_full p.flat s p.param.continuous p.param.injective angles_range⟩
  intro x
  constructor
  · intro j
    have n : x ∉ F '' skin := fun m => j.ne ((s x).1 m).1
    exact (p.split.out n).resolve_right (fun k => by linarith [g _ k])
  intro m
  rw [h _ m]; norm_num

end
end Tame.Subdivision

end
