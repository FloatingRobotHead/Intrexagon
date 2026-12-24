module

public import SweepThreshold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set

def Window (T₀ R B : ℝ) (later redMinus bluePlus redOK : Prop) : Prop :=
  (R < T₀ ∧ ¬redMinus) ∨
    (T₀ < R ∧ redOK ∧ (B < R ∨ ¬later ∨ ¬redMinus ∧ ¬bluePlus))

variable {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F]

theorem window_open {T₀ R B : Z → ℝ} {later redMinus bluePlus redOK : Z → Prop}
    (c : Continuous T₀) (cr : Continuous R) (cb : Continuous B)
    (lc : IsClosed {z | later z}) (rc : IsClosed {z | redMinus z})
    (bc : IsClosed {z | bluePlus z}) (ro : IsOpen {z | redOK z}) :
    IsOpen {z | Window (T₀ z) (R z) (B z) (later z) (redMinus z) (bluePlus z) (redOK z)} :=
  ((isOpen_lt cr c).inter rc.isOpen_compl).union
    ((isOpen_lt c cr).inter (ro.inter ((isOpen_lt cb cr).union
      (lc.isOpen_compl.union (rc.isOpen_compl.inter bc.isOpen_compl)))))

theorem whole_fiber [CompactSpace Z] [T2Space F] {f : Z → F}
    (cf : Continuous f) {g : Z → Prop} (ho : IsOpen {z | g z}) :
    ∃ U : Set F, IsOpen U ∧ ∀ b, b ∈ U ↔ ∀ z, f z = b → g z := by
  refine ⟨(f '' {z | g z}ᶜ)ᶜ,(ho.isClosed_compl.isCompact.image cf).isClosed.isOpen_compl,?_⟩
  intro b
  constructor
  · intro h z eq
    by_contra hn
    exact h ⟨z,hn,eq⟩
  rintro h ⟨z,hn,e⟩
  exact hn (h z e)

theorem near_order {σ T R P : ℝ} (hs : 0 < σ) (hp : |P-T| < σ/4) (gap : σ ≤ |P-R|) :
    (R < P ∧ R < T) ∨ (P < R ∧ T < R) := by
  rcases (sub_ne_zero.mp (abs_pos.mp (hs.trans_le gap))).lt_or_gt with h|h
  · rw [abs_of_neg (sub_neg.mpr h)] at gap
    exact .inr ⟨h,by linarith only [gap,hs,(abs_lt.mp hp).1]⟩
  rw [abs_of_pos (sub_pos.mpr h)] at gap
  exact .inl ⟨h,by linarith only [gap,hs,(abs_lt.mp hp).2]⟩

end Tame.Ray.Box.Mixed.Sweep

end
