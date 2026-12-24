module

public import Intrexagon.PushTogether

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {T : Set Z} {s t δ : ℝ} {u : Z} {x : Strip}
  {M : Strip ≃ₜ Strip}
variable {L V W B P Q : Set ℝ} {H U : Set Z} {z a b ρ r : ℝ}
  {G : Z ≃ₜ Z} {p : ℝ → ℝ} {Zon : ℝ → Set Z}

theorem push_targets (c : ContinuousOn f I) (k : IsCompact I) (j : InjOn f I)
    (q : Thin f I u) (cf : IsClosed F) (free : Free f I F u) (thin : Graph.Thin T)
    (sub : B ⊆ visits f I u)
    (loc : ∀ s ∈ B, ∃ L ∈ 𝓝[I] s, ∃ H a, PushZone f P Q z u Zon L H a)
    (pos : 0 < δ) : ∃ M, Stack.Small M δ ∧ Pushed f I P Q z F u T Zon B M := by
  classical
  choose L n H a h using fun s : B => loc s s.property
  let U (s : B) := {t | L s ∈ 𝓝[I] t}
  have m (s : B) : s.val ∈ interior (U s) :=
    mem_interior_iff_mem_nhds.mpr (durable (eventually_mem_set.mpr (n s)))
  obtain ⟨ι,ct,W,p,g,v⟩ := refine_open (visits_compact k c u) (visits_sparse q) sub
    (fun _ => isOpen_interior) m
  obtain ⟨V,sep,y⟩ := g.rooms c j cf free
  obtain ⟨e,i⟩ := Countable.exists_injective_nat ι
  let d := fun i => min δ (Tame.Placed.scale (e i))
  have tail : Tendsto d cofinite (𝓝 0) := by
    have t : Tendsto e cofinite atTop := by rw [← Nat.cofinite_eq_atTop]; exact i.tendsto_cofinite
    have l := (tendsto_const_nhds (x := δ)).min (Tame.Placed.scale_small.comp t)
    rwa [min_eq_right pos.le] at l
  have bnd (i) : ∃ M, PushBand f I P Q z F u T Zon (W i) (V i) (d i) M := by
    obtain ⟨o,b,x,t⟩ := y i
    have f₀ : ∀ s ∈ W i, L (p i) ∈ 𝓝[I] s := fun s m =>
      (show s ∈ U (p i) from interior_subset (v i m))
    obtain ⟨_,_,y⟩ := band_window c k (g.comp i) (g.sub i) f₀ o b x
    exact band_push (h (p i)) y (g.sub i) c thin t (lt_min pos (Tame.Placed.scale_pos _))
  choose N l using bnd
  exact push_together c l (fun i => (y i).1) sep g.cover sub pos (fun _ => min_le_left _ _) tail

theorem Pushed.thin (y : Pushed f I P Q z F u T Zon B M)
    (conv : OrdConnected I) (q : ∀ v, Thin f I v) (v : Z) : Thin (M ∘ f) I v :=
  thin_of_changed conv q (fun _ h n => (y.change _ h n).chart) v

end
end Tame.Clear

end
