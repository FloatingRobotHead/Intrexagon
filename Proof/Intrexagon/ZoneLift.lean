module

public import Intrexagon.ClopenTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {s t δ : ℝ} {u : Z} {x : Strip}
  {M : Strip ≃ₜ Strip}
variable {L V W : Set ℝ} {U : Set Z} {z a b ρ r : ℝ} {G : Z ≃ₜ Z} {p : ℝ → ℝ}

structure Align (f : ℝ → Strip) (I L V : Set ℝ) (F : Set Strip) (u : Z) (r ρ : ℝ)
    (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  off : ∀ x, x.1 ∉ V → M x = x
  outside : ∀ x, x.2 ∉ ball u r → M x = x
  lt : r < ρ
  site : ∀ s ∈ I, (f s).2 ∈ ball u ρ → (f s).1 ∈ closure V →
    s ∈ L ∧ (f s).1 ∈ V ∧ ∀ᶠ t in 𝓝[I] s, (M (f t)).2 = G (f t).2

theorem WindowAt.lift (w : WindowAt f I L W u V p ρ)
    (d : 0 < r) (l : r < ρ) (safe : ∀ x ∈ ball u r, ∀ z ∈ V, (z,x) ∉ F)
    (ap : PL.Made G) (g : Tip.Supported G u r) :
    ∃ M, Align f I L V F u r ρ G M := by
  obtain ⟨M,m,h,e,y,b⟩ := lift_ball ap d g p w.cont w.bound
  refine ⟨M,m,h,?_,fun x z => e _ (w.off _ z),y,l,?_⟩
  · intro x mx
    by_cases j : x.2 ∈ ball u r
    · exact e _ (w.off _ (fun z => safe _ j _ z mx))
    exact y _ j
  intro s a i v
  obtain ⟨c,t,u⟩ := w.band _ a i v
  exact ⟨c,t,u.mono fun _ q => b _ q⟩

theorem Align.stays (w : Align f I L V F u r ρ G M) :
    (M x).2 ∈ ball u r ↔ x.2 ∈ ball u r := by
  constructor
  · intro m
    exact by_contra fun n => n (by rwa [w.outside _ n] at m)
  intro y
  by_contra n
  exact n (by rw [M.injective (w.outside _ n)]; exact y)

theorem Align.size (w : Align f I L V F u r ρ G M)
    (pos : 0 < δ) (lt : r ≤ δ/2) : Stack.Small M δ := by
  intro x
  by_cases y : x.2 ∈ ball u r
  · have d := (small_ball u pos).mono (ball_subset_ball lt)
    rw [Prod.dist_eq,max_lt_iff,w.height,dist_self]
    exact ⟨pos,d _ (w.stays.mpr y) _ y⟩
  rw [w.outside _ y,dist_self]
  exact pos

theorem Align.inspect (w : Align f I L V F u r ρ G M)
    (c : ContinuousOn f I) (m : s ∈ I) :
    Still f I M s ∨
    (s ∈ L ∧ (f s).1 ∈ V ∧ ∀ᶠ t in 𝓝[I] s, (M (f t)).2 = G (f t).2) := by
  by_cases y : (f s).1 ∈ closure V
  · by_cases q : (f s).2 ∈ ball u ρ
    · exact Or.inr (w.site s m q y)
    left
    have n : r < dist (f s).2 u := w.lt.trans_le (not_lt.mp q)
    filter_upwards [((c.snd s m).dist tendsto_const_nhds).eventually (lt_mem_nhds n)]
      with t a using w.outside _ (fun b => a.not_gt b)
  left
  filter_upwards [(c.fst s m).eventually (isClosed_closure.isOpen_compl.mem_nhds y)]
    with t z using w.off _ (fun h => z (subset_closure h))

theorem Align.quiet (w : Align f I L V F u r ρ G M)
    (c : ContinuousOn f I) (off : ∀ x ∉ U, G x = x)
    (m : s ∈ I) (a : (f s).2 ∉ closure U) : Still f I M s := by
  rcases w.inspect c m with h|⟨_,_,e⟩
  · exact h
  filter_upwards [e,(c.snd s m).eventually (isClosed_closure.isOpen_compl.mem_nhds a)] with t y z
  exact Prod.ext (w.height _) (y.trans (off _ (fun v => z (subset_closure v))))

end
end Tame.Clear

end
