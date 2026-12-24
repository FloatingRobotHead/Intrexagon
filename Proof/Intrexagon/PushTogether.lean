module

public import Intrexagon.PushBand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {T : Set Z} {s t δ : ℝ} {u : Z} {x : Strip}
  {M : Strip ≃ₜ Strip}
variable {B P Q : Set ℝ} {z a b r : ℝ} {G : Z ≃ₜ Z} {p : ℝ → ℝ} {Zon : ℝ → Set Z}
variable {ι : Type} {W₀ V₀ : ι → Set ℝ} {N : ι → Strip ≃ₜ Strip} {d : ι → ℝ}

structure Pushed (f : ℝ → Strip) (I P Q : Set ℝ) (z : ℝ)
    (F : Set Strip) (u : Z) (T : Set Z) (Zon : ℝ → Set Z)
    (B : Set ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  moves : ∀ s ∈ B, (M (f s)).2 ≠ u
  change : ∀ s ∈ I, M (f s) ≠ f s → Entered f I P Q z u Zon M s
  quiet : ∀ s ∈ I, (f s).2 ∈ T → (f s).2 ≠ u → M (f s) = f s → ∀ t ∈ Q, (f t).1 < (f s).1 →
    (f s).2 = (f t).2 → Still f I M s

theorem Entered.transport (e : Entered f I P Q z u Zon M s)
    {G : Strip ≃ₜ Strip} (m : s ∈ I) (a : ∀ᶠ t in 𝓝[I] s, G (f t) = M (f t)) :
    Entered f I P Q z u Zon G s := by
  obtain ⟨b,h,k,n,c,Y,q⟩ := e
  have l := a.self_of_nhdsWithin m
  refine ⟨b,h,l.symm ▸ k,by rwa [l],by rwa [l],Y,?_⟩
  filter_upwards [a,q] with i a b using (congrArg Prod.snd a).trans b

theorem simultaneous_still (c : ContinuousOn f I) (m : s ∈ I) (x : (f s).2 ≠ u)
    (tail : Tendsto d cofinite (𝓝 0))
    (off : ∀ i, ∀ x : Strip, x.2 ∉ ball u (d i) → N i x = x)
    (eq : ∀ i, Still f I (N i) s) :
    ∀ᶠ t in 𝓝[I] s, ∀ i, N i (f t) = f t := by
  obtain ⟨r,p,l⟩ := exists_between (dist_pos.mpr x)
  have fin : {i | ¬ d i < r}.Finite := eventually_cofinite.mp (tail.eventually (gt_mem_nhds p))
  have k : ∀ᶠ t in 𝓝[I] s, ∀ i ∈ {i | ¬ d i < r}, N i (f t) = f t :=
    (eventually_all_finite fin).mpr fun i _ => eq i
  filter_upwards [k,((c.snd s m).dist tendsto_const_nhds).eventually (lt_mem_nhds l)] with t h y i
  rcases lt_or_ge (d i) r with a|a
  · exact off i _ (fun b => (a.trans y).not_gt b)
  exact h i a.not_gt

theorem push_together [Countable ι] (c : ContinuousOn f I)
    (p : ∀ i, PushBand f I P Q z F u T Zon (W₀ i) (V₀ i) (d i) (N i))
    (v : ∀ i, IsOpen (V₀ i)) (dis : Pairwise fun i j => Disjoint (V₀ i) (V₀ j))
    (cover : B ⊆ ⋃ i, W₀ i) (sub : B ⊆ visits f I u)
    (pos : 0 < δ) (sz : ∀ i, d i ≤ δ) (tail : Tendsto d cofinite (𝓝 0)) :
    ∃ M, Stack.Small M δ ∧ Pushed f I P Q z F u T Zon B M := by
  let S (i) := (Prod.fst ⁻¹' V₀ i : Set Strip)
  have h : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ n => Disjoint.preimage _ (dis n)
  have nul (ε) (e : 0 < ε) : ∀ᶠ i in cofinite, Stack.Small (N i) ε :=
    (tail.eventually (gt_mem_nhds e)).mono fun i l x => ((p i).short x).trans l
  obtain ⟨M,m,on,off⟩ := countable_place h (fun i x n => (p i).off _ n)
    (fun i => (p i).approx) nul
  refine ⟨M,?_,m,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases a : ∀ i, x ∉ S i
    · rw [off _ a,dist_self]; exact pos
    obtain ⟨i,q⟩ := not_forall_not.mp a
    rw [on _ _ q]
    exact ((p i).short x).trans_le (sz i)
  · intro x
    by_cases a : ∀ i, x ∉ S i
    · rw [off _ a]
    obtain ⟨i,q⟩ := not_forall_not.mp a
    rw [on _ _ q,(p i).height]
  · intro x r
    by_cases a : ∀ i, x ∉ S i
    · exact off _ a
    obtain ⟨i,q⟩ := not_forall_not.mp a
    exact (on _ _ q).trans ((p i).fixed r)
  · intro s b
    obtain ⟨i,k⟩ := mem_iUnion.mp (cover b)
    have x : f s ∈ S i := by
      by_contra n
      exact (p i).moves s k (by rw [(p i).off _ n]; exact (sub b).2)
    rw [on _ _ x]
    exact (p i).moves s k
  · intro s b n
    obtain ⟨i,q⟩ := not_forall_not.mp (fun e => n (off _ e))
    have y : ∀ᶠ t in 𝓝[I] s, M (f t) = N i (f t) := by
      filter_upwards [(c.fst s b).eventually ((v i).mem_nhds q)] with t r using on i _ r
    exact ((p i).cases _ b |>.resolve_right fun z => n ((on _ _ q).trans z.1)).transport b y
  intro s b x n eq t l w e
  have all (i) : Still f I (N i) s := by
    rcases (p i).cases _ b with a|k
    · have y : N i (f s) = f s := by
        by_cases m : f s ∈ S i
        · exact (on _ _ m).symm.trans eq
        exact (p i).off _ m
      exact (a.clear t l w (by rwa [y])).elim
    exact k.2 x
  filter_upwards [simultaneous_still c b n tail (fun i => (p i).outside) all] with j y
  by_cases a : ∀ i, f j ∉ S i
  · exact off _ a
  obtain ⟨i,q⟩ := not_forall_not.mp a
  exact (on _ _ q).trans (y _)

end
end Tame.Clear

end
