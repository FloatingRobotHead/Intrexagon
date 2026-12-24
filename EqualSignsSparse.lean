module

public import CommonRecord
public import ReflectMix
public import ReflectBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Displacement
noncomputable section
variable {K : Knot} {P I : Set Space} {t : ℝ}
    (D : ConeTest K) {x : D.S}

theorem inactive_zero (E : PlaneEquation P) (sec : SectionInterval K P I)
    (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) :
    ∀ᶠ z in 𝓝 x.val, ∀ i, K.curve (D.time x.val i) ∉ K.activeImage P →
      ∀ r : Space → ℝ, (∀ y ∈ I, r y = 0) → D.heights E (fun _ => r) z i = 0 := by
  let t := timesOf (τ := D.τ) D.hw D.hs
  have frame : ∀ᶠ z in 𝓝 x.val, ∀ j,
      K.curve (t x.val (frameIndex j)) ∉ K.activeImage P →
      K.curve (t z (frameIndex j)) ∈ I := by
    simp only [eventually_all]
    intro j off
    have m : K.curve (t x.val (frameIndex j)) ∈ I := by
      rw [show K.curve (t x.val (frameIndex j)) = (D.base x).val j from
        six_frame K D.hw D.hs x.val.1 x.val.2.1 x.val.2.2.1 j]
      exact inside j
    exact (((continuous_apply (frameIndex j)).comp (timesOf_cont D.hw D.hs)).tendsto _).eventually
      (sec.near m (flat_of_inactive E.closed (sec.on_plane m) off))
  filter_upwards [D.inactive_heights (x := x) E on,frame] with z h v i off r hr
  rw [heights,h i off,zero_add]
  fin_cases i
  · rfl
  · exact hr _ (v 1 off)
  · exact hr _ (v 3 off)
  · exact hr _ (v 2 off)
  · exact hr _ (v 0 off)
  rfl

theorem no_new_near (E : PlaneEquation P) (sec : SectionInterval K P I)
    (reg : D.Regular) (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, ∀ r : Space → ℝ, (∀ y ∈ I, r y = 0) →
      D.AdjustedHits E.n (fun _ => r) (fun _ _ => 0) 1 z →
      ∀ i, D.heights E (fun _ => r) z i = 0 := by
  have real := reg.real _ x.property
  filter_upwards [D.adjusted_mix E real (reg.interior _ x.property),D.near_zero (x := x) real sp,
    D.inactive_zero E sec inside on] with z mixz rigid vanish r hr hit
  apply rigid _ (fun i off => vanish i off r hr)
  simpa only [div_one,target,map_zero,zero_div,Prod.mk_zero_zero] using mixz _ _ 1 one_pos hit

end
end Tame.Ray.Box.ConeTest

end
