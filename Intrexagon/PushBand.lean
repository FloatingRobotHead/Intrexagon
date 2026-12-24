module

public import Intrexagon.ZoneLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {T : Set Z} {s t δ : ℝ} {u : Z} {x : Strip}
  {M : Strip ≃ₜ Strip}
variable {L V W P Q : Set ℝ} {H U : Set Z} {z a b ρ r : ℝ} {G : Z ≃ₜ Z} {p : ℝ → ℝ}
  {Zon : ℝ → Set Z}

structure Entered (f : ℝ → Strip) (I P Q : Set ℝ) (z : ℝ)
    (u : Z) (Zon : ℝ → Set Z) (M : Strip ≃ₜ Strip) (s : ℝ) : Prop where
  piece : s ∈ P
  above : z < (f s).1
  inside : (M (f s)).2 ∈ Zon s
  leaves : (M (f s)).2 ≠ u
  clear : ∀ t ∈ Q, (f t).1 < (f s).1 → (M (f s)).2 ≠ (f t).2
  chart : localChart f I M s

structure PushBand (f : ℝ → Strip) (I P Q : Set ℝ) (z : ℝ)
    (F : Set Strip) (u : Z) (T : Set Z) (Zon : ℝ → Set Z)
    (W V : Set ℝ) (δ : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  off : ∀ x, x.1 ∉ V → M x = x
  outside : ∀ x, x.2 ∉ ball u δ → M x = x
  short : Stack.Small M δ
  moves : ∀ s ∈ W, (M (f s)).2 ≠ u
  cases : ∀ s ∈ I, Entered f I P Q z u Zon M s ∨
    (M (f s) = f s ∧ ((f s).2 ∈ T → Still f I M s))

theorem band_push (h : PushZone f P Q z u Zon L H a)
    (y : WindowAt f I L W u V p ρ) (w : W ⊆ visits f I u) (c : ContinuousOn f I)
    (q : Graph.Thin T) (safe : ∀ᶠ x in 𝓝 u, ∀ z ∈ V, (z,x) ∉ F) (d : 0 < δ) :
    ∃ M, PushBand f I P Q z F u T Zon W V δ M := by
  obtain ⟨r,v,e⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds _ (half_pos (lt_min y.pos (half_pos d))))
      (safe.and h.shield))
  let γ := min r (min ρ (δ/2)/2)
  have l := lt_min v (half_pos (lt_min y.pos (half_pos d)))
  have lt : γ < min ρ (δ/2) := (min_le_right _ _).trans_lt (half_lt_self (lt_min y.pos (half_pos d)))
  have sr : ball u γ ⊆ ball u r := ball_subset_ball (min_le_left _ _)
  obtain ⟨G,U,ap,_,m,sub,edge,off,enter⟩ := inward_hull h.shape h.thick h.touch q (ball_mem_nhds u l)
  have small : U ⊆ ball u γ := subset_closure.trans sub
  have supp : Tip.Supported G u γ := fun x b => off x (fun z => b.not_gt (small z))
  obtain ⟨M,g⟩ := y.lift l (lt.trans_le (min_le_left _ _)) (fun x a => (e (sr a)).2.1) ap supp
  have bnd : γ < δ/2 := lt.trans_le (min_le_right _ _)
  have atU (s) (a : s ∈ I) (i : (f s).2 ∈ U) (b : (f s).1 ∈ closure V) :
      Entered f I P Q z u Zon M s := by
    obtain ⟨p,_,chart⟩ := g.site _ a (ball_subset_ball g.lt.le (small i)) b
    obtain ⟨mem,hi,lo,fH,inc⟩ := h.piece _ p
    have inH : (M (f s)).2 ∈ interior H := (chart.self_of_nhdsWithin a).symm ▸ enter _ i fH
    refine ⟨mem,hi,inc (interior_subset inH),fun y => h.rim (y ▸ inH),?_,G,chart⟩
    intro t mt l eq
    exact (e (sr (g.stays.mpr (small i)))).2.2 _ mt (l.trans lo).le eq.symm inH
  refine ⟨M,g.approx,g.height,g.fixed,g.off,
    fun x a => g.outside _ (fun u => a (ball_subset_ball (bnd.trans (half_lt_self d)).le u)),
    g.size d bnd.le,?_,?_⟩
  · intro s v
    exact (atU _ (w v).1 ((w v).2.symm ▸ m) (subset_closure (y.marked _ v))).leaves
  intro s v
  by_cases z : (f s).1 ∈ closure V
  · by_cases a : (f s).2 ∈ U
    · exact Or.inl (atU _ v a z)
    right
    refine ⟨?_,fun t => g.quiet c off v (fun x => a (edge _ t x))⟩
    rcases g.inspect c v with s|⟨_,_,e⟩
    · exact s.at_point v
    exact Prod.ext (g.height _) ((e.self_of_nhdsWithin v).trans (off _ a))
  right
  have st : Still f I M s := by
    filter_upwards [(c.fst s v).eventually (isClosed_closure.isOpen_compl.mem_nhds z)] with t n
    exact g.off _ (fun h => n (subset_closure h))
  exact ⟨st.at_point v,fun _ => st⟩

end
end Tame.Clear

end
