module

public import Intrexagon.BrownShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

structure Collapse (q f : V → V) (a : V) : Prop where
  proper : IsProperMap q
  onto : Surjective q
  single : ∀ y, y ≠ a → Simple q y
  near : ∀ᶠ y in 𝓝 a, ∀ x, q x = y ↔ f x = y

namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖) {H : V ≃ₜ V} (s : Slide a b v H)
include p h

theorem initial (m : ‖y‖ < r) : row f v r x = y ↔ f x = y := by
  have l := p.copies (x := x) h 0 m
  simp only [node_zero,add_zero] at l
  rw [l]
  constructor
  · rintro ⟨u,_,e,rfl⟩; exact e
  exact fun e => ⟨x,(p.stays _).mp (by rwa [e]),e,rfl⟩

theorem before (m : ‖y‖ < r) : row f v r x = y - v ↔ x = y - v := by
  have e (n) : r ≤ dist (y - v) (node v n) := by
    have g : 4*r < dist (node v 0) (node v (n+1)) := separate h (by omega)
    rw [node_zero,dist_zero_left] at g
    rw [dist_eq_norm,sub_sub,add_comm v,← node_succ]
    linarith [norm_le_norm_sub_add (node v (n+1)) y,norm_sub_rev y (node v (n+1)),p.pos]
  constructor
  · intro t
    have w (n) : r ≤ dist x (node v n) :=
      not_lt.mp (fun k => (e n).not_gt (t ▸ (p.same h n).mpr k))
    exact (p.outside w).symm.trans t
  intro t
  rw [t,p.outside e]

include s

theorem cancel [ProperSpace V] : ∃ q, Collapse q f a := by
  let d := p.liftData h s
  let q := (Homeomorph.addRight v) ∘ d.up
  have co : Continuous d.up := d.cont_up
  have pr : IsProperMap d.up := by
    apply isProperMap_of_comp_of_t2 co (p.continuous h)
    rw [show row f v r ∘ d.up = H ∘ row f v r from funext d.above]
    exact H.isProperMap.comp (p.proper h)
  have near : ∀ᶠ z in 𝓝 a, ∀ x, q x = z ↔ f x = z := by
    have sh : ∀ᶠ z in 𝓝 a, H z = z - v := by simpa only [node_zero,add_zero] using s.first 0
    filter_upwards [sh,continuousAt_id.norm.eventually (gt_mem_nhds p.left)] with z u k x
    change ‖z‖ < r at k
    change d.up x + v = z ↔ f x = z
    rw [← eq_sub_iff_add_eq,← p.before h k,d.above,← u,H.injective.eq_iff,p.initial h k]
  refine ⟨q,⟨(Homeomorph.addRight v).isProperMap.comp pr,
    (Homeomorph.addRight v).surjective.comp d.onto_up,?_,near⟩⟩
  intro z ne x y e m
  apply d.only ((Homeomorph.addRight v).injective (e.trans m.symm))
  intro i
  apply s.moves i
  intro w
  exact ne (e.symm.trans ((near.self_of_nhds _).mpr ((p.initial h p.left).mp w)))

end Pinch
end
end Tame.Brown

end
