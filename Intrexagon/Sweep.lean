module

public import Intrexagon.StageProfiles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def bad (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) :=
  {x : Z | ∃ s ∈ I, ∃ t ∈ I, R s t ∧ (f s).2 = x ∧ (f t).2 = x}

def localChart (f : ℝ → Strip) (I : Set ℝ) (M : Strip ≃ₜ Strip) (s : ℝ) :=
  ∃ G : Z ≃ₜ Z, ∀ᶠ t in 𝓝[I] s, (M (f t)).2 = G (f t).2

structure Sweep (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop)
    (F : Set Strip) (D K : Set Z) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  outside : ∀ x, x.2 ∉ D → M x = x
  chart : ∀ s ∈ I, (f s).2 ∈ D → localChart f I M s
  remaining : ∀ s ∈ I, ∀ t ∈ I, R s t → (M (f s)).2 = (M (f t)).2 →
    M (f s) = f s ∧ M (f t) = f t ∧ (f s).2 ∉ K

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip}
  {D K : Set Z} {s t δ : ℝ} {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}

theorem short_in_patch (height : ∀ x, (M x).1 = x.1)
    (off : ∀ x : Strip, x.2 ∉ D → M x = x) (pos : 0 < δ)
    (diam : ∀ x ∈ D, ∀ y ∈ D, dist x y < δ) : Stack.Small M δ := by
  intro x
  by_cases a : x.2 ∈ D
  · rw [Prod.dist_eq,max_lt_iff,height,dist_self]
    exact ⟨pos,diam _ ((stays_in_patch off).mpr a) _ a⟩
  rw [off x a,dist_self]
  exact pos

theorem Sweep.reduces (p : Sweep f I R F D K M) :
    bad (M ∘ f) I R ⊆ bad f I R \ K := by
  rintro x ⟨s,a,t,b,r,e,y⟩
  obtain ⟨m,n,l⟩ := p.remaining _ a _ b r (e.trans y.symm)
  simp only [Function.comp_apply,m,n] at e y
  exact ⟨⟨s,a,t,b,r,e,y⟩,e ▸ l⟩

theorem thin_of_changed (conv : OrdConnected I)
    (h : ∀ v, Thin f I v)
    (a : ∀ s ∈ I, M (f s) ≠ f s → localChart f I M s) (v : Z) : Thin (M ∘ f) I v := by
  apply (h v).preserve conv
  intro x m right y ne
  obtain ⟨G,d⟩ := a x m (fun e => ne ((congrArg Prod.snd e).symm.trans y))
  exact ((h (G.symm v)).frequently_ne right |>.and_eventually
    (d.filter_mono (nhdsWithin_le_of_mem right))).mono fun _ z b =>
      z.1 (G.eq_symm_apply.mpr (z.2.symm.trans b))

theorem Sweep.thin (p : Sweep f I R F D K M) (h : ∀ v, Thin f I v)
    (conv : OrdConnected I) (v : Z) : Thin (M ∘ f) I v :=
  thin_of_changed conv h (fun _ m n => p.chart _ m (by_contra fun z => n (p.outside _ z))) v

end
end Tame.Clear

end
