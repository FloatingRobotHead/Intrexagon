module

public import OrderedHex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology

def MarkerOrder (e i j f g t : ℝ) : Prop :=
  (e < i ∧ i < j ∧ j < f ∧ f < g ∧ g < t ∧ t < e+1) ∨
  (t < g ∧ g < f ∧ f < j ∧ j < i ∧ i < e ∧ e < t+1)

def MarkedOrder (b : Bool) (e m q f g t : ℝ) : Prop :=
  MarkerOrder e (if b then m else q) (if b then q else m) f g t

variable {e i j f g t : ℝ}

def Inserted (b : Bool) (m : ℝ) (p : Fin 5 → ℝ) : Prop :=
  MarkedOrder b (p 0) m (p 1) (p 2) (p 3) (p 4)

theorem Inserted.stable {p : Fin 5 → ℝ} {b : Bool} {m : ℝ} (h : Inserted b m p) :
    ∀ᶠ v in 𝓝 p, Inserted b m v := by
  have op : IsOpen {v | Inserted b m v} := by
    unfold Inserted MarkedOrder MarkerOrder
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Set.ofPred_or,Set.ofPred_and]
    all_goals
      apply IsOpen.union <;> repeat' apply IsOpen.inter
      all_goals apply isOpen_lt <;> fun_prop
  exact op.mem_nhds h

theorem read_marker {K : Knot} (ord : MarkerOrder e i j f g t)
    (hex : Minor.Certified ![K.curve e,K.curve i,K.curve j,K.curve f,K.curve g,K.curve t]) :
    Minor.HasCertificate K := by
  rcases ord with h | ⟨tg,gf,fj,ji,ie,et⟩
  · exact Directions.ordered_hex (Or.inl h) hex
  · have per : K.curve (e-1) = K.curve e := by
      simpa only [sub_add_cancel] using (K.periodic (e-1)).symm
    rw [← per] at hex
    exact Directions.ordered_hex (Or.inr ⟨sub_lt_iff_lt_add.mpr et,tg,gf,fj,ji,
      by simpa only [sub_add_cancel] using ie⟩) hex

end Tame.Triangle

end
