module

public import Intrexagon.PlanarTip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

def Liftable (D : Set Z) (G : Z ≃ₜ Z) :=
  ∀ s : ℝ → ℝ, Continuous s → (∀ z, s z ∈ Icc (0:ℝ) 1) →
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧
      (∀ x, (M x).1 = x.1) ∧ (∀ x, s x.1 = 0 → M x = x) ∧
      (∀ x, x.2 ∉ D → M x = x) ∧ (∀ x, s x.1 = 1 → (M x).2 = G x.2)

variable {D B : Set Z} {G H : Z ≃ₜ Z} {u : Z} {ρ : ℝ}

theorem Liftable.refl (D : Set Z) : Liftable D (Homeomorph.refl Z) :=
  fun _ _ _ => ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Liftable.mono (g : Liftable D G) (t : D ⊆ B) : Liftable B G := by
  intro s p q
  obtain ⟨M,m,h,e,x,f⟩ := g s p q
  exact ⟨M,m,h,e,fun _ z => x _ (fun o => z (t o)),f⟩

theorem Liftable.trans (g : Liftable D G) (h : Liftable D H) : Liftable D (G.trans H) := by
  intro s p q
  obtain ⟨M,m,k,e,x,f⟩ := g s p q
  obtain ⟨N,n,y,t,d,w⟩ := h s p q
  refine ⟨M.trans N,m.trans n,fun z => (y _).trans (k z),?_,?_,?_⟩
  · intro z a
    rw [Homeomorph.trans_apply,e _ a,t _ a]
  · intro z a
    rw [Homeomorph.trans_apply,x _ a,d _ a]
  intro z a
  rw [Homeomorph.trans_apply,w _ (by rwa [k]),f _ a,Homeomorph.trans_apply]

theorem lift_ball (ap : PL.Made G) (p : 0 < ρ) (w : Tip.Supported G u ρ) :
    Liftable (ball u ρ) G := by
  intro s d v
  obtain ⟨M,m,e⟩ := w.taper ap p d (fun t => (v t).1)
  refine ⟨M,m,?_,?_,?_,?_⟩
  · intro x
    rw [e,Tip.tube]
  · intro x n
    rw [e,Tip.tube,n]
    simp [Tip.pinch]
  · intro x n
    have z : ρ ≤ dist x.2 u := not_lt.mp n
    rw [e,Tip.tube,w.pinch_fixed (by rw [abs_of_nonneg (v _).1]; exact (v _).2) z]
  intro x y
  rw [e,Tip.tube,y,Tip.pinch_one]

end
end Tame.Clear

end
