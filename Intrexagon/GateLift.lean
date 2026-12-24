module

public import Intrexagon.HalfCylinder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {u : Z} {M : Strip ≃ₜ Strip}
variable {a d ρ : ℝ}
variable {X E : Set Z} {G : Z ≃ₜ Z} {η : ℝ}

theorem DoubleSite.low_order (h : DoubleSite f A C P Q b d)
    (c : HalfCylinder f (Icc A C) z G M)
    (s : Supported G (f b).2 ρ)
    (far : ∀ i ∈ P, z ≤ (f i).1 → dist (f i).2 (f b).2 < ρ →
      ∀ j ∈ Q, (f j).1 < z → dist (f j).2 (f b).2 < ρ → (f i).2 ≠ G (f j).2) :
    WholeBefore (M ∘ f) (Omit P b d) (Omit Q b d) := by
  intro i mi j mj eq
  simp only [Function.comp_apply,c.height] at eq ⊢
  rcases lt_or_ge (f i).1 z with y|y
  · rcases lt_or_ge (f j).1 z with t|t
    · rw [c.low _ (h.tk.first mi.1) y,c.low _ (h.tk.last mj.1) t] at eq
      exact h.ord i mi j mj (G.injective eq)
    exact y.le.trans t
  rw [c.top _ y] at eq
  rcases lt_or_ge (f j).1 z with t|t
  · rw [c.low _ (h.tk.last mj.1) t] at eq
    rcases lt_or_ge (dist (f j).2 (f b).2) ρ with l|l
    · exact (far i mi.1 y (eq.symm ▸ s.stays l) j mj.1 t l eq).elim
    exact h.ord i mi j mj (eq.trans (s _ l))
  rw [c.top _ t] at eq
  exact h.ord i mi j mj eq

theorem lift_gate : LiftGate := by
  intro f A C P Q b d z h g
  apply CloseRanks.seq
  intro δ pos
  obtain ⟨E,a⟩ := g.above h
  obtain ⟨X,t⟩ := g.below h
  obtain ⟨α,pa,e⟩ := a.near
  obtain ⟨β,pb,y⟩ := t.near
  obtain ⟨η,pη,w⟩ := g.free.room h.tk.comp h.tk.cont
  let ρ := min (min α β) (min η (δ/3))
  have p : 0 < ρ := lt_min (lt_min pa pb) (lt_min pη (by positivity))
  have ra : ρ ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have rb : ρ ≤ β := (min_le_left _ _).trans (min_le_right _ _)
  have rη : ρ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have rd : ρ ≤ δ/3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨H,k,s,l⟩ := separate a.comp a.conn a.hit a.other t.tip (g.only h a t) ρ p
  obtain ⟨M,c,v⟩ := below_cylinder w k.symm s.symm p rη (δ := δ) (by linarith)
  have o := h.low_order c s.symm (fun i m r q j n u d eq =>
    l _ (e i m r (q.trans_le ra))
      (by rw [eq,Homeomorph.apply_symm_apply]; exact y j n u.le (d.trans_le rb)))
  refine ⟨M,c.ap,v,(h.move (c.thin h.tk.cont ordConnected_Icc h.thin) o).different ?_⟩
  simp only [Function.comp_apply,c.low b (Ioo_subset_Icc_self h.cut) g.low,
    c.top _ g.high.le,← g.same]
  intro eq
  have z' := (H.symm_apply_eq.mp eq).symm
  exact l _ a.hit (by rw [z']; exact t.hit)

theorem DoubleSite.repair (h : DoubleSite f A C P Q b d) : CloseRanks f P Q :=
  h.by_gate lift_gate

end
end Tame.Tip

end
