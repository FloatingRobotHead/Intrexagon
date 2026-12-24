module

public import Intrexagon.AwayMiddle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}

variable {G : Set Strip} {U W : Set ℝ}

def Preserves (m : Mode) (f : ℝ → Strip) (P Q : Set ℝ) (M : Strip ≃ₜ Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
    ¬ Signed m (f i).2.2 →
      (M : Strip → Strip) =ᶠ[𝓝 (f i)] id ∧ (M : Strip → Strip) =ᶠ[𝓝 (f j)] id

structure Cleanup (m : Mode) (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q V : Set ℝ)
    (F : Set Strip) (δ : ℝ) : Prop extends Cleared M f I P Q V F δ where
  preserves : Preserves m f P Q M
  still : EqOn M id (stillSet δ m)

theorem Preserves.join (e : Preserves m f P Q M)
    (a : Preserves m (M ∘ f) P Q N) : Preserves m f P Q (M.trans N) := by
  intro i mi j mj lt eq no
  obtain ⟨u,v⟩ := e i mi j mj lt eq no
  have x : (M ∘ f) i = f i := u.eq_of_nhds
  have y : (M ∘ f) j = f j := v.eq_of_nhds
  have b := a i mi j mj (by rwa [x,y]) (by rwa [x,y]) (by rwa [x])
  rw [x,y] at b
  constructor
  · filter_upwards [u,b.1] with z r w
    exact (congrArg N r).trans w
  filter_upwards [v,b.2] with z r w
  exact (congrArg N r).trans w

theorem eq_trans (u : EqOn M id F) (v : EqOn N id F) : EqOn (M.trans N) id F :=
  fun _ h => (congrArg N (u h)).trans (v h)

theorem Cleanup.join (e : Cleanup m M f I P Q U F (δ/2))
    (a : Cleanup m N (M ∘ f) I P Q V G (δ/2))
    (sub : G ⊆ F) (un : W ⊆ U ∪ V) (su : U ⊆ W) (sv : V ⊆ W) :
    Cleanup m (M.trans N) f I P Q W G δ := by
  have sm : stillSet δ m ⊆ stillSet (δ/2) m := by
    have z : 0 ≤ δ/2 := dist_nonneg.trans (e.short 0).le
    exact fun _ y => ⟨y.1,by linarith [y.2]⟩
  refine ⟨⟨e.appr.trans a.appr,small_pair e.short a.short,eq_trans (e.fixed.mono sub) a.fixed,
    fun h _ i j => (a.lock (sv.trans h) _ i j).trans (e.lock (su.trans h) _ i j),
    fun i b => (a.horiz i b).trans (e.horiz i b),?_,
    fun L R d h => a.thin L R d (e.thin L R d h)⟩,e.preserves.join a.preserves,
    eq_trans (e.still.mono sm) (a.still.mono sm)⟩
  intro i mi j mj l y
  obtain ⟨b,c,n⟩ := a.remains _ mi _ mj l y
  change (N ((M ∘ f) j)).1 < (N ((M ∘ f) i)).1 at l
  change (N ((M ∘ f) i)).2 = (N ((M ∘ f) j)).2 at y
  rw [b,c] at l y
  obtain ⟨d,r,g⟩ := e.remains _ mi _ mj l y
  rw [Function.comp_apply,d] at n
  exact ⟨b.trans d,c.trans r,fun w => (un w).elim g n⟩

theorem Cleanup.narrow (e : Cleanup m M f I P Q U F δ) (su : U = W)
    (sub : G ⊆ F) : Cleanup m M f I P Q W G δ := by
  subst W
  exact { e with fixed := e.fixed.mono sub }

theorem Cleanup.straight (e : Cleared M f I P Q V F δ) : Cleanup .straight M f I P Q V F δ :=
  ⟨e,fun _ _ _ _ _ _ n => (n (.inr rfl)).elim,fun _ v => by cases v.1⟩

theorem Cleanup.raw (e : Cleanup m M (Chord.image J K p) I P Q {y | Signed m y} F δ) :
    Cleared M (Chord.image J K p) I P Q {y | Signed m y} F δ ∧
    Protects J K p m P Q M (Chord.image J K p) ∧ StillAway J K p m (Chord.image J K p) I δ M :=
  ⟨e.toCleared,fun i mi j mj b => e.preserves i mi j mj b.lt b.same.symm,
    still_yields (no_lower _ _) e.still⟩

end
end Tame.Level

end
