module
public import Tangent

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)} {S T : Finset V}

theorem Tangent.motion {x A : V → ℝ} (h : Tangent x A) (p : present K S) (hx : x ∈ K.core S) :
    ∀ᶠ r : ℝ in 𝓝 0, x + r • A ∈ K.core S := by
  simpa only [nhdsWithin_univ] using near_core (U := univ) (u := A) p hx
    (fun i hi => h.2 i (hx.2 i hi)) h.1 (fun i _ hi _ _ => by simp [h.2 i hi])

theorem Positive.mix {A B : V → ℝ} (h : Positive u v S A) (g : Positive u v S B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1) : Positive u v S (a • A + b • B) := by
  unfold Positive at *
  rw [mix_combine,dot_combo]
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_add] at ab
    simpa [← e,ab] using g
  exact add_pos_of_pos_of_nonneg (mul_pos e h) (mul_nonneg hb g.le)

namespace Decomposition
variable (D : Decomposition K v W Z)

def Field (u : Orientation V) (G : Coords V → Coords V) : Prop :=
  ∀ x i, x = D.a i ∨ x = D.b i → Frame u v i.val.1 i.val.2 x (G x)

end Decomposition
end
end WeakSakuma.Position
end
