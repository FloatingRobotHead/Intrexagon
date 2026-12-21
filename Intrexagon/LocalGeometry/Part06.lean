module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.Foundations
public import Intrexagon.TrefoilGeometry
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.LocalGeometry.Part05

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.ZoneLift -/
section

/-!
# Exact planar action on all marks inside a selected band
-/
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

/-! ## Intrexagon.PushBand -/
section

/-!
# Driving one band into its assigned convex interior
-/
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

/-! ## Intrexagon.PushTogether -/
section

/-!
# Countably many inward movements with stationary surviving errors
-/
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

/-! ## Intrexagon.PushTargets -/
section

/-!
# Clearing all protected upper offenders at one cut projection
-/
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

/-! ## Intrexagon.HalfCylinder -/
section

/-!
# A plane homeomorphism acting below one free level
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {e i j l z δ : ℝ} {f : ℝ → Strip} {u : Z} {M : Strip ≃ₜ Strip}
variable {a d ρ : ℝ}
variable {I : Set ℝ} {G : Z ≃ₜ Z} {η : ℝ}

structure HalfCylinder (f : ℝ → Strip) (I : Set ℝ) (z : ℝ)
    (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip) : Prop where
  ap : PL.Made M
  height : ∀ x, (M x).1 = x.1
  top : ∀ x : Strip, z ≤ x.1 → M x = x
  low : ∀ i ∈ I, (f i).1 < z → (M (f i)).2 = G (f i).2

theorem HalfCylinder.thin (m : HalfCylinder f I z G M) (c : ContinuousOn f I)
    (conv : OrdConnected I) (q : ∀ v, Thin f I v) :
    ∀ v, Thin (M ∘ f) I v := by
  apply Clear.thin_of_changed conv q
  intro i mi n
  have l := lt_of_not_ge fun e => n (m.top (f i) e)
  refine ⟨G,?_⟩
  filter_upwards [self_mem_nhdsWithin,(c.fst i mi).eventually (gt_mem_nhds l)] with j h t
    using m.low j h t

theorem MissHeight.room (w : MissHeight f I u z) (k : IsCompact I) (c : ContinuousOn f I) :
    ∃ η > 0, ∀ i ∈ I, dist (f i).2 u < η → η ≤ |z - (f i).1| := by
  have v : (z,u) ∉ f '' I := by
    rintro ⟨i,m,e⟩
    exact w _ m (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨η,p,g⟩ := Metric.mem_nhds_iff.mp
    ((k.image_of_continuousOn c).isClosed.isOpen_compl.mem_nhds v)
  refine ⟨η,p,fun i m d => le_of_not_gt fun h => ?_⟩
  have y : f i ∈ ball (z,u) η := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by rw [dist_comm,Real.dist_eq]; exact h,d⟩
  exact g y (mem_image_of_mem f m)

theorem below_cylinder (gap : ∀ i ∈ I, dist (f i).2 u < η → η ≤ |z - (f i).1|)
    (ap : PL.Made G) (s : Supported G u ρ) (p : 0 < ρ) (y : ρ ≤ η) (w : 2*ρ < δ) :
    ∃ M, HalfCylinder f I z G M ∧ Stack.Small M δ := by
  let a (t : ℝ) := max 0 (min 1 ((z-t)/η))
  have pη := p.trans_le y
  have bound (t) : |a t| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ a t from le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨M,g,e⟩ := s.taper ap p (show Continuous a by unfold a; fun_prop)
    (fun t => le_max_left _ _)
  refine ⟨M,⟨g,fun x => by rw [e,tube],?_,?_⟩,?_⟩
  · intro x h
    have q : a x.1 = 0 := max_eq_left
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pη.le))
    rw [e,tube,q]
    simp [pinch]
  · intro i m l
    rw [e,tube]
    change pinch G u (a (f i).1) (f i).2 = _
    rcases lt_or_ge (dist (f i).2 u) ρ with h|h
    · have g0 := gap i m (h.trans_le y)
      rw [abs_of_pos (sub_pos.mpr l)] at g0
      have v := (one_le_div pη).mpr g0
      rw [show a (f i).1 = 1 by unfold a; rw [min_eq_left v,max_eq_right zero_le_one],pinch_one]
    rw [s.pinch_fixed (bound _) h,s _ h]
  intro x
  rw [e,tube,Prod.dist_eq,max_lt_iff,dist_self]
  refine ⟨by linarith,?_⟩
  exact (s.pinch_bound p x.2 (a x.1)).trans_lt
    ((mul_le_of_le_one_left (by positivity) (bound _)).trans_lt w)

end
end Tame.Tip
end

/-! ## Intrexagon.GateLift -/
section

/-!
# Opening coincident cuts and completing the two repairs
-/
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

/-! ## Intrexagon.MiddleFrame -/
section

/-!
# Closed low middle from open comparisons on an embedded thin arc
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {f : ℝ → Strip} {L l t r R a i j e s p δ : ℝ} {v : Z} {M : Strip ≃ₜ Strip} {J : Camera}
  {K : Knot} {m : Mode}

def wings (L l r R : ℝ) : Set ℝ := Ico L l ∪ Ioc r R

structure PairFrame (f : ℝ → Strip) (L l r R : ℝ) : Prop where
  left : L < l
  gap : l < r
  right : r < R
  cont : ContinuousOn f (Icc L R)
  inj : InjOn f (Icc L R)
  thin : ∀ v, Thin f (Icc L R) v

def OpenLow (f : ℝ → Strip) (L l r R : ℝ) :=
  OpenMotion f L R (Ioo l r) (wings L l r R) ∅

theorem PairFrame.whole (h : PairFrame f L l r R) : L < R :=
  (h.left.trans h.gap).trans h.right

theorem PairFrame.moved (h : PairFrame f L l r R)
    (q : ∀ v, Thin (M ∘ f) (Icc L R) v) : PairFrame (M ∘ f) L l r R :=
  ⟨h.left,h.gap,h.right,M.continuous.comp_continuousOn h.cont,
    M.injective.injOn.comp h.inj (mapsTo_univ _ _),q⟩

theorem PairFrame.middle (h : PairFrame f L l r R) : Icc l r ⊆ Icc L R :=
  Icc_subset_Icc h.left.le h.right.le

theorem PairFrame.exterior (h : PairFrame f L l r R) : Icc L l ∪ Icc r R ⊆ Icc L R :=
  union_subset (Icc_subset_Icc le_rfl (h.gap.trans h.right).le)
    (Icc_subset_Icc (h.left.trans h.gap).le le_rfl)

theorem PairFrame.pieces (h : PairFrame f L l r R) :
    Pieces f (Icc L R) (Ioo l r) (wings L l r R) :=
  ⟨isCompact_Icc,h.cont,h.inj,Ioo_subset_Icc_self.trans h.middle,
    (union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self).trans h.exterior⟩

theorem PairFrame.edges (h : PairFrame f L l r R) :
    Tip.Edges (Icc L l ∪ Icc r R) l r := by
  rintro i (mi|mi)
  · refine ⟨L,l,h.left,subset_union_left,?_,fun _ => .inr rfl,
      fun e => (h.gap.not_ge (e ▸ mi.2)).elim⟩
    have w := gt_mem_nhds (mi.2.trans_lt h.gap)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds w] with x n t
    exact n.resolve_right fun z => t.not_ge z.1
  refine ⟨r,R,h.right,subset_union_right,?_,fun e => (h.gap.not_ge (e ▸ mi.1)).elim,
    fun _ => .inl rfl⟩
  have w := lt_mem_nhds (h.gap.trans_le mi.1)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds w] with x n t
  exact n.resolve_left fun z => t.not_ge z.2

theorem PairFrame.site (h : PairFrame f L l r R)
    (o : WholeBefore f (Ioo l r) (wings L l r R)) :
    Tip.DoubleSite f L R (Icc l r) (Icc L l ∪ Icc r R) l r := by
  have lg := h.gap
  refine ⟨⟨h.left,lg.trans h.right⟩,⟨h.left.trans lg,h.right⟩,lg.ne,
    ⟨isCompact_Icc,h.cont,h.inj,h.middle,h.exterior⟩,h.thin,isCompact_Icc,
    isCompact_Icc.union isCompact_Icc,
    ⟨left_mem_Icc.mpr lg.le,.inl (right_mem_Icc.mpr h.left.le)⟩,
    ⟨right_mem_Icc.mpr lg.le,.inr (left_mem_Icc.mpr h.right.le)⟩,
    fun _ _ => ⟨l,r,lg,Subset.rfl,self_mem_nhdsWithin,fun _ => .inl rfl,fun _ => .inr rfl⟩,
    h.edges,?_,?_,?_⟩
  · rintro i mi (n|n)
    · exact .inl (le_antisymm n.2 mi.1)
    exact .inr (le_antisymm mi.2 n.1)
  · intro i m
    simp only [mem_union,mem_Icc] at *
    grind
  intro i mi j mj
  apply o i ⟨mi.1.1.lt_of_ne mi.2.1.symm,mi.1.2.lt_of_ne mi.2.2⟩ j
  exact mj.1.imp (fun e => ⟨e.1,e.2.lt_of_ne mj.2.1⟩) (fun e => ⟨e.1.lt_of_ne mj.2.2.symm,e.2⟩)

theorem PairFrame.closed (h : PairFrame f L l r R) (o : OpenLow f L l r R) :
    Tip.CloseRanks f (Icc l r) (Icc L l ∪ Icc r R) := by
  apply Tip.CloseRanks.seq
  intro δ pos
  obtain ⟨M,a,s,_,y,q⟩ := o δ pos
  exact ⟨M,a,s,((h.moved q).site y).repair⟩

theorem PairFrame.movable (h : PairFrame (Chord.image J K p) L l r R)
    (o : OpenLow (Chord.image J K p) L l r R) : Movable J K p L l r R := by
  intro δ pos
  obtain ⟨M,a,s,v⟩ := h.closed o δ pos
  exact ⟨M,a,s,EitherOrder.three (.inl v)⟩

end
end Tame.Level
end

/-! ## Intrexagon.HighErrors -/
section

/-!
# Preserving the original germs at residual conflicts
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {A b C e p L t R δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a l r : ℝ} {H : Set Z}
variable {u : Z} {Zon : ℝ → Set Z}

def highErrors (f : ℝ → Strip) (P Q : Set ℝ) (u : Z) (z : ℝ) :=
  {s ∈ conflicts f P Q | (f s).2 = u ∧ z < (f s).1}

def GapAt (f : ℝ → Strip) (I : Set ℝ) (u : Z) (z : ℝ) :=
  ∀ s ∈ I, (f s).2 = u → (f s).1 ≠ z

theorem Capped.gap (cap : Capped f b Y) (h : HalfFrame f A b C t P Q F)
    (k : IsCompact Y) (s : Y ⊆ P) :
    ∃ z < (f b).1, GapAt f (Icc A C) (f b).2 z ∧
      ∀ i ∈ Y, (f i).2 = (f b).2 → (f i).1 < z := by
  have g := h.tk
  have v := g.cont.mono (s.trans g.first)
  obtain ⟨a,l,m⟩ := compact_below (visits_compact k v (f b).2) (v.fst.mono (fun _ h => h.1))
    (fun _ y => cap _ y.1 y.2)
  obtain ⟨z,c,az,zb⟩ := ((h.thin (f b).2).gaps g.comp g.cont g.inj).exists_between l
  exact ⟨z,zb,c,fun i x y => (m i ⟨x,y⟩).trans az⟩

structure HighPush (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (z : ℝ)
    (F : Set Strip) (Zon : ℝ → Set Z) (M : Strip ≃ₜ Strip) : Prop
    extends Pushed f (Icc A C) P Q z F (f b).2 (ErrorFootprint f P Q) Zon
      (highErrors f P Q (f b).2 z) M where
  gap : GapAt f (Icc A C) (f b).2 z
  cut : z < (f b).1

structure MarkedRanks (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) : Prop where
  tk : Pieces f (Icc A C) P Q
  mb : b ∈ Icc A C
  off : b ∉ P
  split : Disjoint P Q
  near : ∀ j ∈ Q, ∀ᶠ t in 𝓝[Icc A C] j, t ∈ Q

theorem HalfFrame.ranked (h : HalfFrame f A b C t P Q F) : MarkedRanks f A b C P Q := by
  refine ⟨h.tk,Ioo_subset_Icc_self h.cut,?_,split_disjoint h.div,?_⟩
  · rcases h.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun m => lt_irrefl _ m.2
    exact fun m => lt_irrefl _ m.1
  intro j mj
  have n : j ≠ b := by
    rcases h.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mj.1.ne'
    exact mj.2.ne
  exact (split_stable h.div (h.tk.last mj) n).mono fun _ v => v.2.mpr mj

theorem HighPush.other (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) : EqOn (M ∘ f) f (insert b Q) := by
  intro s m
  have y := insert_subset h.mb h.tk.last
  by_contra n
  have w := (p.change _ (y m) n).piece
  rcases m with e|v
  · subst s
    exact h.off w
  exact disjoint_left.mp h.split w v

theorem HighPush.right_still (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (mj : j ∈ Q) : Still f (Icc A C) M j := by
  filter_upwards [h.near j mj] with k v
  exact p.other h (mem_insert_of_mem _ v)

theorem HighPush.low (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (m : i ∈ P) (n : j ∈ Q)
    (l : ((M ∘ f) j).1 < ((M ∘ f) i).1) (e : ((M ∘ f) i).2 = ((M ∘ f) j).2) :
    M (f i) = f i ∧ (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧
      ((f i).2 = (f b).2 → (f i).1 < z) := by
  have x := h.tk.first m
  simp only [Function.comp_apply,p.height] at l
  rw [p.other h (mem_insert_of_mem _ n),Function.comp_apply] at e
  have fixed : M (f i) = f i := by_contra fun a => (p.change _ x a).clear _ n l e
  rw [fixed] at e
  refine ⟨fixed,l,e,fun y => lt_of_not_ge ?_⟩
  intro a
  exact p.moves i ⟨⟨m,j,n,l,e⟩,y,a.lt_of_ne (p.gap _ x y).symm⟩ (by rwa [fixed])

theorem HighPush.traced (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (a : Traced J K e f (Icc A C) P Q) :
    Traced J K e (M ∘ f) (Icc A C) P Q := by
  intro i mi j mj l g
  obtain ⟨fix,lt,v,at_u⟩ := p.low h mi mj l g
  have m := h.tk.first mi
  have st : Still f (Icc A C) M i := by
    by_cases y : (f i).2 = (f b).2
    · filter_upwards [self_mem_nhdsWithin,(h.tk.cont.fst i m).eventually (gt_mem_nhds (at_u y))]
        with k u x using by_contra fun r => x.not_gt (p.change _ u r).above
    exact p.quiet _ m ⟨i,⟨mi,j,mj,lt,v⟩,rfl⟩ y fix j mj lt v
  have b := a i mi j mj lt v
  exact ⟨b.aligned,b.off,b.weak,b.high.still st,b.low.still (p.right_still h mj)⟩

theorem HighPush.low_band (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (hit : (f b).2 ∈ ErrorFootprint (M ∘ f) P Q) :
    ∀ s ∈ P, ((M ∘ f) s).2 = (f b).2 → ((M ∘ f) s).1 < z := by
  obtain ⟨i,⟨m,j,n,l,e⟩,y⟩ := hit
  obtain ⟨fix,lt,w,v⟩ := p.low h m n l e
  have ei : (f i).2 = (f b).2 := (congrArg Prod.snd fix).symm.trans y
  have x := lt.trans (v ei)
  intro s a g
  by_contra! q
  have jn := p.other h (mem_insert_of_mem _ n)
  have ls := (congrArg Prod.fst jn).trans_lt (x.trans_le q)
  have es := g.trans (ei.symm.trans (w.trans (congrArg Prod.snd jn).symm))
  obtain ⟨u,_,_,r⟩ := p.low h a n ls es
  exact q.not_gt ((congrArg Prod.fst u).trans_lt (r ((congrArg Prod.snd u).symm.trans g)))

theorem GuardAt.push_high (g : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (nz : ordinate J K p b ≠ 0)
    (c : Capped f b Y) (pos : 0 < δ) :
    ∃ z M, Stack.Small M δ ∧ HighPush f A b C P Q z F (nearbyHull (proj J K p) P b) M := by
  obtain ⟨k,y⟩ := g.outer
  obtain ⟨z,low,gap,high⟩ := c.gap h.frame k y
  let B := highErrors f P Q (f b).2 z
  have s : B ⊆ visits f (Icc A C) (f b).2 := fun i m => ⟨h.frame.tk.first m.1.1,m.2.1⟩
  have free : Tame.Clear.Free f (Icc A C) F (f b).2 := by
    intro i m a
    obtain rfl := h.frame.locked i m.1 a
    have mb := Ioo_subset_Icc_self h.frame.cut
    have e := (h.fiber.2 nz b mb rfl).1.here mb
    exact h.apart ((congrArg Prod.snd e).trans_ne nz) m.2
  have loc : ∀ i ∈ B, ∃ V ∈ 𝓝[Icc A C] i, ∃ H a, PushZone f P Q z (f b).2
      (nearbyHull (proj J K p) P b) V H a := by
    rintro i ⟨⟨mi,j,mj,l,e⟩,u,w⟩
    exact g.push_zone h nz ⟨mi,fun m => w.not_gt (high i m u)⟩ u w mj e.symm l
  obtain ⟨M,b,r⟩ := push_targets h.frame.tk.cont h.frame.tk.comp h.frame.tk.inj
    (h.frame.thin _) h.frame.closed free h.weak.small s loc pos
  exact ⟨z,M,b,r,gap,low⟩

end
end Tame.Level
end

/-! ## Intrexagon.PreparedTip -/
section

/-!
# If an error survives, all low-rank visits lie strictly below the cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

def Tracks (g : ℝ → Strip) (b : ℝ) (P : Set ℝ) (y : ℝ → Z) :=
  ∀ V ∈ 𝓝[insert b P] b, ∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ convexHull ℝ (y '' V)

structure PreparedTip (J : Camera) (K : Knot) (p L t R A b C : ℝ)
    (f g : ℝ → Strip) (P Q Y : Set ℝ) (F : Set Strip) : Prop where
  base : OrdinaryData J K p L t R A b C f P Q F
  guard : GuardAt J K p A b C P Q Y
  nz : ordinate J K p b ≠ 0
  frame : HalfFrame g A b C t P Q F
  center : g t ∈ F → (g t).2 ∉ ErrorFootprint g P Q
  apart : (g t).2 ≠ (g b).2
  traces : Traced J K p g (Icc A C) P Q
  weak : WeakErrors g (Icc A C) P Q
  equal : EqOn g f (insert b Q)
  buffer : ∃ z < (g b).1, ∀ s ∈ P, (g s).2 = (g b).2 → (g s).1 < z
  tracks : Tracks g b P (proj J K p)

def PreparedMoves : Prop :=
  ∀ {J K p L t R A b C f g P Q Y F}, PreparedTip J K p L t R A b C f g P Q Y F →
    OpenMotion g A C P Q F

variable {A b C e p L t R ε δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a d l r : ℝ}

theorem HighPush.tracks (w : HighPush f A b C P Q z F (nearbyHull (proj J K p) P b) M)
    (h : MarkedRanks f A b C P Q) (view : SameView J K p f (Icc A C) b) :
    Tracks (M ∘ f) b P (proj J K p) := by
  intro V v
  have sub : insert b P ⊆ Icc A C := insert_subset h.mb h.tk.first
  obtain ⟨ρ,q,j⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr v))
  filter_upwards [self_mem_nhdsWithin,v,view.filter_mono (nhdsWithin_mono _ sub),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b (half_pos q))] with s m n y d
  by_cases e : M (f s) = f s
  · exact subset_convexHull ℝ _ ⟨s,n,(congrArg Prod.snd e).trans y |>.symm⟩
  have l : 2 * dist s b < ρ := by linarith [mem_ball.mp d]
  have t : P ∩ ball b (2 * dist s b) ⊆ V :=
    fun _ h => j (ball_subset_ball l.le h.2) (mem_insert_of_mem _ h.1)
  exact convexHull_mono (image_mono t) (w.change _ (sub m) e).inside

theorem PreparedMoves.capped (w : PreparedMoves) (h : OrdinaryData J K p L t R A b C f P Q F)
    (nz : ordinate J K p b ≠ 0) (r : GuardAt J K p A b C P Q Y) (cap : Capped f b Y) :
    OpenMotion f A C P Q F := by
  intro δ pos
  obtain ⟨ε,e,stable⟩ := h.frame.stable
  have q := half_pos pos
  obtain ⟨z,M,m,a⟩ := r.push_high h nz cap (lt_min e q)
  have fr := stable M (fun x => (m x).trans_le (min_le_left _ _)) a.fixed
    (a.thin ordConnected_Icc h.frame.thin)
  have n := (a.traced h.frame.ranked h.traces).errors fr.tk h.dust.sparse
  have pt : M (f t) = f t := h.pin.elim (fun u => a.fixed u)
    (fun u => a.other h.frame.ranked (mem_insert_of_mem _ u))
  have y : (M ∘ f) t ∈ F → ((M ∘ f) t).2 ∉ ErrorFootprint (M ∘ f) P Q := by
    rintro pin ⟨i,⟨mi,j,mj,lt,eq⟩,hit⟩
    obtain ⟨z,v,e,_⟩ := a.low h.frame.ranked mi mj lt eq
    simp only [Function.comp_apply,z,pt] at hit pin
    exact h.center pin ⟨i,⟨mi,j,mj,v,e⟩,hit⟩
  have l := a.other h.frame.ranked
  have b0 : (M ∘ f) b = f b := l (mem_insert _ _)
  have motion : OpenMotion (M ∘ f) A C P Q F := by
    by_cases hit : (f b).2 ∈ ErrorFootprint (M ∘ f) P Q
    · have mb := Ioo_subset_Icc_self h.frame.cut
      have same := (h.fiber.2 nz b mb rfl).1
      have tr := a.tracks h.frame.ranked same
      refine w (f := f) (Y := Y) ⟨h,r,nz,fr,y,?_,a.traced h.frame.ranked h.traces,n,l,?_,tr⟩
      · rw [b0]
        simp only [Function.comp_apply,pt]
        exact h.apart ((congrArg Prod.snd (same.here mb)).trans_ne nz)
      rw [b0]
      exact ⟨z,a.cut,a.low_band h.frame.ranked hit⟩
    exact open_of_clear_cut fr n y (by rwa [b0])
  obtain ⟨N,d,s,k,o,x⟩ := motion _ q
  exact ⟨_,a.approx.trans d,small_pair (fun u => (m u).trans_le (min_le_right _ _)) s,
    fixed_trans a.fixed k,o,x⟩

/-- The guard and its nonzero height survive capping. Apply the high
push directly, even when the cap has already eliminated the last error. -/
theorem PreparedMoves.clear (w : PreparedMoves) (h : OrdinaryData J K p L t R A b C f P Q F) :
    OpenMotion f A C P Q F := by
  by_cases hit : (f b).2 ∈ ErrorFootprint f P Q
  · obtain ⟨nz,guard⟩ := h.guided hit
    obtain ⟨Y,r⟩ := guard.has_outer
    intro δ pos
    obtain ⟨M,ap,m,fix,g,c⟩ := h.cap nz r (half_pos pos)
    obtain ⟨N,a,n,v,y,q⟩ := w.capped g nz r c _ (half_pos pos)
    exact ⟨_,ap.trans a,small_pair m n,fixed_trans fix v,y,q⟩
  exact open_of_clear_cut h.frame h.weak h.center hit

end
end Tame.Level
end

/-! ## Intrexagon.Clearance -/
section

/-!
# Moving the cut off the thin set after separating a short tip
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {X E H T U : Set Z} {u : Z} {r : ℝ} {G N : Z ≃ₜ Z}

structure Clearance (u : Z) (X E T : Set Z) (r : ℝ) (G : Z ≃ₜ Z) : Prop where
  approx : PL.Made G
  support : Tip.Supported G u r
  cut : G u ∉ E
  stays : ∀ x ∈ X, G x ∈ E → G x = x ∧ (x ∈ T → Engulf.Germ G x)

theorem skip_bump (t : Graph.Thin T) (o : IsOpen U) (m : u ∈ U) :
    ∃ N : Z ≃ₜ Z, PL.Made N ∧ (∀ y ∉ U, N y = y) ∧ N u ∉ T := by
  have b : 0 < buffer Uᶜ u := buffer_pos (by rw [o.isClosed_compl.closure_eq]; exact not_not.mpr m)
  let Q : ℝ → Z := fun s => u + buffer Uᶜ u • (s,(0:ℝ))
  have c : Continuous Q := by unfold Q; fun_prop
  let a := (1:ℝ)/4
  have p : 0 < a := by unfold a; norm_num
  have z : ¬ Q '' Icc 0 a ⊆ T := by
    intro h
    have e := t.disconnected _ h (isPreconnected_Icc.image _ c.continuousOn)
      (mem_image_of_mem Q (left_mem_Icc.mpr p.le)) (mem_image_of_mem Q (right_mem_Icc.mpr p.le))
    have w := congrArg Prod.fst e
    simp only [Q,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,add_zero] at w
    exact (mul_pos b p).ne (by linarith)
  obtain ⟨_,⟨s,ms,rfl⟩,n⟩ := not_subset.mp z
  have l : ‖(s,(0:ℝ))‖ < 1/2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ms.1,norm_zero,max_lt_iff]
    exact ⟨ms.2.trans_lt (by unfold a; norm_num),by norm_num⟩
  obtain ⟨N,g,e,y⟩ := inward o l
  exact ⟨N,g,e,fun w => n (by rw [(y _ m).1] at w; exact w)⟩

theorem Clearance.skip (g : Clearance u X E T r G)
    (t : Graph.Thin T) (k : IsCompact E) (p : 0 < r) :
    ∃ N, Clearance u X E T r N ∧ N u ∉ T := by
  have y : G u ∈ ball u r := g.support.stays ((dist_self _).trans_lt p)
  obtain ⟨U,o,b,s⟩ := normal_exists_closure_subset (isClosed_singleton (x := G u))
    (isOpen_ball.inter k.isClosed.isOpen_compl) (singleton_subset_iff.mpr ⟨y,g.cut⟩)
  obtain ⟨N,n,w,z⟩ := skip_bump t o (b (mem_singleton _))
  have st (x) (m : x ∈ E) : Engulf.Germ N x := by
    have e : x ∉ closure U := fun v => (s v).2 m
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with a h using
      w _ (fun y => h (subset_closure y))
  have old (x) (a : N x ∈ E) : x ∈ E := (N.injective (st _ a).here) ▸ a
  refine ⟨G.trans N,⟨g.approx.trans n,?_,fun a => g.cut (old _ a),?_⟩,z⟩
  · intro x l
    rw [Homeomorph.trans_apply,g.support _ l]
    exact w _ fun v => l.not_gt (s (subset_closure v)).1
  intro x m e
  have v := old _ e
  obtain ⟨a,j⟩ := g.stays _ m v
  exact ⟨((st _ v).here).trans a,fun h => (j h).join (st _ (a ▸ v))⟩

theorem clear_convex (c : Convex ℝ H) (big : (interior H).Nonempty)
    (a : u ∈ X) (sub : X ⊆ H) (h : ∀ᶠ v in 𝓝 u, v ∈ E → v ∉ interior H)
    (t : Graph.Thin T) (p : 0 < r) :
    ∃ G, Clearance u X E T r G := by
  obtain ⟨G,U,g,_,m,b,s,z,q⟩ := inward_hull c big (sub a) t (inter_mem (ball_mem_nhds u p) h)
  have d : U ⊆ ball u r := fun _ v => (b (subset_closure v)).1
  have sup : Tip.Supported G u r := fun x a => z _ (fun e => a.not_gt (d e))
  have good (x) (a : x ∈ X) (n : x ∈ U) : G x ∉ E := by
    have y : G x ∈ U := by_contra fun k => k (by rw [G.injective (z _ k)]; exact n)
    exact fun e => (b (subset_closure y)).2 e (q _ n (sub a))
  refine ⟨G,g,sup,good _ a m,?_⟩
  intro x w e
  have n := fun y => good x w y e
  refine ⟨z _ n,fun h => ?_⟩
  have l : x ∉ closure U := fun y => n (s x h y)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds l] with v k using z _ (fun q => k (subset_closure q))

theorem clear_straight (cut : Tip.SoleTip X u) (a : u ∈ X)
    (meet : X ∩ E ⊆ {u}) (k : IsCompact U) (c : IsConnected U)
    (more : ∃ v ∈ U, v ≠ u) (m : u ∈ U) (edge : U ∩ X ⊆ {u})
    (near : ∀ᶠ v in 𝓝 u, v ∈ E → v ∈ U) (T : Set Z) (p : 0 < r) :
    ∃ G, Clearance u X E T r G := by
  obtain ⟨d,l,s⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨N,g,b,f⟩ := Tip.separate k c.2 m more cut edge (min d r) (lt_min l p)
  have off (x) (v : x ∈ X) (e : N.symm x ∈ E) : False := by
    have m : N.symm x ∈ ball u d := by
      by_contra n
      have z : N.symm x = x :=
        (b _ ((min_le_left _ _).trans (not_lt.mp n))).symm.trans (N.apply_symm_apply _)
      have y : x = u := meet ⟨v,z ▸ e⟩
      exact n (by rw [z,y]; exact mem_ball_self l)
    exact f _ (s m e) (by rwa [N.apply_symm_apply])
  exact ⟨N.symm,g.symm,fun _ z => b.symm _ ((min_le_right _ _).trans z),
    fun e => off u a e,fun _ m e => (off _ m e).elim⟩

end
end Tame.Clear
end

/-! ## Intrexagon.OpposingTrace -/
section

/-!
# A compact connected trace of the low opposing visits
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p t δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
variable {x y z a d l r : ℝ}
variable {g : ℝ → Strip} {u : Z} {X T E U : Set Z} {w ρ : ℝ}

def belowTimes (g : ℝ → Strip) (Q : Set ℝ) (b z : ℝ) :=
  {j ∈ insert b Q | (g j).1 ≤ z}

def belowTrace (g : ℝ → Strip) (Q : Set ℝ) (b z : ℝ) :=
  Tip.shadow g (belowTimes g Q b z)

theorem below_in (h : HalfFrame g A b C t P Q F) :
    belowTimes g Q b z ⊆ Icc A C :=
  fun _ v => insert_subset (Ioo_subset_Icc_self h.cut) h.tk.last v.1

theorem below_compact (h : HalfFrame g A b C t P Q F) (z : ℝ) :
    IsCompact (belowTimes g Q b z) := by
  obtain ⟨_,_,_,e,_⟩ := (Tip.intervals h).2
  have k : IsCompact (insert b Q) := by rw [e]; exact isCompact_Icc
  have sub := insert_subset (Ioo_subset_Icc_self h.cut) h.tk.last
  exact k.of_isClosed_subset ((h.tk.cont.fst.mono sub).preimage_isClosed_of_isClosed
    k.isClosed (isClosed_Iic (a := z))) (fun _ m => m.1)

theorem below_last (m : j ∈ belowTimes g Q b z) (l : z < (g b).1) : j ∈ Q :=
  m.1.resolve_left fun e => l.not_ge (e ▸ m.2)

theorem local_clearance (q : ∀ᶠ v in 𝓝 u, v ∈ E → v ∈ U)
    (g : ∀ r > 0, ∃ G, Clearance u X U T r G ∧ G u ∉ T)
    (p : 0 < δ) :
    ∃ G, Clearance u X E T δ G ∧ G u ∉ T := by
  obtain ⟨ρ,y,a⟩ := Metric.mem_nhds_iff.mp q
  obtain ⟨r,d,z⟩ := exists_between (lt_min p y)
  have l := (lt_min_iff.mp z).2
  obtain ⟨G,h,b⟩ := g r d
  refine ⟨G,⟨h.approx,fun x m => h.support x (le_trans (lt_min_iff.mp z).1.le m),
    fun m => h.cut (a ((h.support.stays ((dist_self _).trans_lt d)).trans l) m),?_⟩,b⟩
  intro x m n
  by_cases k : G x ∈ ball u ρ
  · exact h.stays _ m (a k n)
  have e := G.injective (h.support _ (l.le.trans (not_lt.mp k)))
  refine ⟨e,fun _ => ?_⟩
  rw [e] at k
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds (l.trans_le (not_lt.mp k)))] with v y using h.support v (le_of_lt y)

/-- Clearance uses only the local intersection of the projected traces.
Apply it on the lower exterior intervals and on the upper middle interval. -/
theorem straight_trace {D : Set ℝ} (ac : A < C) (c : ContinuousOn g (Icc A C))
    (thin : Thin g (Icc A C) (g b).2)
    (k : IsCompact D) (inc : D ⊆ Icc A C)
    (sx : Tip.SoleTip X (g b).2) (mx : (g b).2 ∈ X)
    (near : ∀ i ∈ D, ∀ᶠ j in 𝓝[Icc A C] i, (g j).2 ∈ X → (g j).2 = (g b).2)
    (T : Set Z) (pos : 0 < δ) :
    ∃ G, Clearance (g b).2 X (Tip.shadow g D) T δ G := by
  let B := visits g D (g b).2
  have cp : IsCompact B := visits_compact k (c.mono inc) _
  by_cases n : B.Nonempty
  · obtain ⟨W,bw⟩ := enlarge ac c thin cp n
      (fun _ m => ⟨inc m.1,m.2⟩) (fun i m => near i m.1)
    have hit : (g b).2 ∈ Tip.shadow g W := by
      obtain ⟨j,t⟩ := n
      exact ⟨j,mem_of_mem_nhdsWithin (inc t.1) (bw.thick _ t),t.2⟩
    refine clear_straight sx mx ?_ (bw.compact.image_of_continuousOn (c.snd.mono bw.sub))
      bw.conn bw.other hit ?_ ?_ T pos
    · rintro _ ⟨v,j,a,rfl⟩
      exact (near j a).self_of_nhdsWithin (inc a) v
    · rintro _ ⟨⟨j,a,rfl⟩,v⟩
      exact bw.keep j a v
    obtain ⟨ρ,p,y⟩ := Tip.localize k (c.snd.mono inc) (p := fun j => j ∈ W)
      (fun _ m z => nhdsWithin_mono _ inc (bw.thick _ ⟨m,z⟩))
    filter_upwards [ball_mem_nhds (g b).2 p] with v h w
    obtain ⟨j,f,rfl⟩ := w
    exact ⟨j,y j f h,rfl⟩
  refine ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Z)).made,
    fun _ _ => rfl,?_,fun _ _ _ => ⟨rfl,fun _ => Eventually.of_forall fun _ => rfl⟩⟩
  rintro ⟨j,m,e⟩
  exact n ⟨j,m,e⟩

theorem MarkedRanks.straight_lower {D : Set ℝ} (h : MarkedRanks g A b C P Q)
    (ac : A < C) (thin : Thin g (Icc A C) (g b).2)
    (k : IsCompact D) (m : D ⊆ {i ∈ Q | (g i).1 ≤ z})
    (l0 : z < w)
    (sx : Tip.SoleTip X (g b).2) (mx : (g b).2 ∈ X)
    (line : ∀ j ∈ Q, (g j).1 < w → (g j).2 ∈ X → (g j).2 = (g b).2)
    (T : Set Z) (pos : 0 < δ) :
    ∃ G, Clearance (g b).2 X (Tip.shadow g D) T δ G := by
  have inc : D ⊆ Icc A C := fun _ t => h.tk.last (m t).1
  refine straight_trace ac h.tk.cont thin k inc sx mx ?_ T pos
  intro i mi
  filter_upwards [h.near _ (m mi).1,(h.tk.cont.fst i (inc mi)).eventually
    (gt_mem_nhds ((m mi).2.trans_lt l0))] with j w lt using line j w lt

end
end Tame.Level
end

/-! ## Intrexagon.ShortRegion -/
section

/-!
# A final protected interval around a prepared cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ} {H : Set Z}
variable {g : ℝ → Strip} {u : Z} {X T : Set Z} {w : ℝ}

theorem PreparedTip.last (h : PreparedTip J K p L t R A b C f g P Q Y F) :
    g b = f b := h.equal (mem_insert _ _)

theorem PreparedTip.off (h : PreparedTip J K p L t R A b C f g P Q Y F) :
    (g b).2.2 ≠ 0 := by
  have e := (h.base.fiber.2 h.nz b (Ioo_subset_Icc_self h.frame.cut) rfl).1.here
    (Ioo_subset_Icc_self h.frame.cut)
  rw [h.last,e]
  exact h.nz

/-- An interval shrunk at a marked endpoint still has that endpoint. -/
theorem endpoint_window (xy : x < y) (edge : x = b ∨ y = b)
    {p : ℝ → Prop} (e : ∀ᶠ i in 𝓝[Icc x y] b, p i) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ Icc x y ∧ Icc l r ∈ 𝓝[Icc x y] b ∧
      (l = b ∨ r = b) ∧ (∀ i ∈ Icc l r, p i) := by
  have w : b ∈ Icc x y := edge.elim (fun h => h ▸ left_mem_Icc.mpr xy.le)
    (fun h => h ▸ right_mem_Icc.mpr xy.le)
  obtain ⟨l,r,q,a,n,k⟩ := Tip.window xy w e
  have m := mem_of_mem_nhdsWithin w n
  obtain ⟨xl,ry⟩ := Icc_subset_Icc_iff q.le |>.mp a
  exact ⟨l,r,q,a,n,edge.imp (fun h => le_antisymm m.1 (h.symm.trans_le xl))
    (fun h => le_antisymm (ry.trans_eq h) m.2),k⟩

theorem first_window (h : HalfFrame g A b C t P Q F) {p : ℝ → Prop}
    (e : ∀ᶠ i in 𝓝[insert b P] b, p i) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ insert b P ∧ Icc l r ∈ 𝓝[insert b P] b ∧
      (l = b ∨ r = b) ∧ (∀ i ∈ Icc l r, p i) := by
  obtain ⟨x,y,z,s,v⟩ := (Tip.intervals h).1
  rw [s] at e ⊢
  exact endpoint_window z v e

theorem near_between (v : Icc l r ∈ 𝓝[D] b) :
    ∀ᶠ s in 𝓝[D] b, s = b ∨ s ∈ Ioo l r := by
  have ends (u : ℝ) : ∀ᶠ x in 𝓝 b, x = u → x = b := by
    by_cases e : b = u
    · exact Eventually.of_forall fun _ m => m.trans e.symm
    exact (eventually_ne_nhds e).mono fun _ x h => (x h).elim
  filter_upwards [v,((ends l).and (ends r)).filter_mono nhdsWithin_le_nhds] with x m h
  exact or_iff_not_imp_left.mpr fun u =>
    ⟨m.1.lt_of_ne (fun k => u (h.1 k.symm)),m.2.lt_of_ne (fun k => u (h.2 k))⟩

def TipProtected (g : ℝ → Strip) (b : ℝ) (P Q : Set ℝ) :=
  ∀ z < (g b).1, ∃ H : Set Z, Convex ℝ H ∧
    (∀ᶠ v in 𝓝 (g b).2, v ∈ belowTrace g Q b z → v ∉ interior H) ∧
    ∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ H ∧ (s = b ∨ (s ∈ P ∧
      (s ∈ conflicts g P Q → (interior H).Nonempty)))

/-- The same shield works along one rank and along the middle rank of
two cuts. Strict interior is needed only at an actual conflict. -/
theorem TipProtected.of_shields (dust : Graph.CleanPlane J K p) (law : LineLaw J K p .plane)
    (equ : EqOn g f (insert b Q)) (tr : Traced J K p g D P Q)
    (tracks : Tracks g b P (proj J K p))
    (shields : ∀ z < (f b).1, ∃ l r, Icc l r ∈ 𝓝[insert b P] b ∧ r < l+1 ∧
      (∀ u ∈ Icc l r, front J K p u) ∧ Shield f Q (f b).2 z (body J K p l r)) :
    TipProtected g b P Q := by
  intro z low
  have last : g b = f b := equ (mem_insert _ _)
  obtain ⟨l,r,k,short,live,safe⟩ := shields z (by rwa [← last])
  refine ⟨body J K p l r,convex_convexHull ℝ _,?_,?_⟩
  · rw [last]
    filter_upwards [safe] with u z
    rintro ⟨j,m,rfl⟩
    have s := equ m.1
    exact z j (below_last m low) ((congrArg Prod.fst s.symm).trans_le m.2) (congrArg Prod.snd s.symm)
  filter_upwards [tracks _ k,near_between k,self_mem_nhdsWithin] with s x e ms
  refine ⟨x,or_iff_not_imp_left.mpr fun ne => ⟨ms.resolve_left ne,?_⟩⟩
  rintro ⟨a,j,b,v,u⟩
  have o := tr _ a _ b v u
  exact dust.thick law o.aligned o.off o.weak (e.resolve_left ne) short live

theorem PreparedTip.region (h : PreparedTip J K p L t R A b C f g P Q Y F)
    : TipProtected g b P Q := by
  apply TipProtected.of_shields h.base.dust h.base.survey.lines h.equal h.traces h.tracks
  intro z zb
  have n := Ioo_subset_Icc_self h.frame.cut
  obtain ⟨V,v,all⟩ := h.guard.shields h.base h.nz n rfl
    (z := z) (fun _ _ _ l => l.trans_lt zb)
  have y : b ∉ Y := fun m => h.guard.not_cut m rfl
  have q : ∀ᶠ i in 𝓝[insert b P] b, i ∈ V ∧ i ∉ Y :=
    mem_nhdsWithin_of_mem_nhds (inter_mem v (h.guard.outer.1.isClosed.isOpen_compl.mem_nhds y))
  obtain ⟨l,r,lr,d,k,_,inside⟩ := first_window h.frame q
  have sub : Icc l r ⊆ Icc A C := d.trans
    (insert_subset n h.frame.tk.first)
  have ss : Icc l r ⊆ insert b (P \ Y) :=
    fun _ m => (d m).imp_right fun x => ⟨x,(inside _ m).2⟩
  exact ⟨l,r,k,h.base.short (sub (left_mem_Icc.mpr lr.le)) (sub (right_mem_Icc.mpr lr.le)),
    fun _ x => h.base.live _ (sub x),all l r lr (fun _ m => (inside _ m).1) ss⟩

/-- The convex and straight alternatives use the same protected interval
for one cut and for a cut in a pair. Only the opposing visits near the
marked column need to be represented by the compact set D. -/
theorem TipProtected.zone (region_low : TipProtected g b P Q)
    (h : MarkedRanks g A b C P Q) (ac : A < C) (small : Thin g (Icc A C) (g b).2)
    (window : ∀ {p : ℝ → Prop}, (∀ᶠ i in 𝓝[insert b P] b, p i) →
      ∃ x y, x < y ∧ Icc x y ⊆ insert b P ∧ Icc x y ∈ 𝓝[insert b P] b ∧
        (x = b ∨ y = b) ∧ (∀ i ∈ Icc x y, p i))
    {D : Set ℝ} (kD : IsCompact D) (sub : D ⊆ belowTimes g Q b z)
    (core : ∀ᶠ v in 𝓝 (g b).2, v ∈ belowTrace g Q b z → v ∈ Tip.shadow g D)
    (low : z < (g b).1) (no : ∀ i ∈ P, (g i).2 = (g b).2 → (g i).1 < z)
    (thin : Graph.Thin T) :
    ∃ X, (∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ X) ∧
      ∀ δ > 0, ∃ G, Clearance (g b).2 X (belowTrace g Q b z) T δ G ∧ G (g b).2 ∉ T := by
  obtain ⟨w,l0,d⟩ := exists_between low
  have c := h.tk.cont
  have s := insert_subset h.mb h.tk.first
  have bm := mem_insert b P
  obtain ⟨H,hH,q,region⟩ := region_low _ low
  obtain ⟨x,y,xy,i,n,k,m⟩ := window (region.and
    ((c.fst.mono s b bm).eventually (lt_mem_nhds d)))
  let X := Tip.shadow g (Icc x y)
  have eb := mem_of_mem_nhdsWithin bm n
  have here : (g b).2 ∈ X := ⟨_,eb,rfl⟩
  refine ⟨X,?_,?_⟩
  · filter_upwards [n] with s v using ⟨s,v,rfl⟩
  intro δ p
  apply local_clearance core _ p
  intro ρ p
  suffices ∃ G, Clearance (g b).2 X (Tip.shadow g D) T ρ G by
    obtain ⟨_,a⟩ := this
    have inc : D ⊆ Icc A C := fun _ t => h.tk.last (below_last (sub t) low)
    exact a.skip thin (kD.image_of_continuousOn (c.snd.mono inc)) p
  by_cases b0 : (interior H).Nonempty
  · apply clear_convex hH b0 here _ _ thin p
    · rintro _ ⟨j,v,rfl⟩
      exact (m _ v).1.1
    filter_upwards [q] with v y
    rintro ⟨j,a,rfl⟩
    exact y ⟨j,sub a,rfl⟩
  have cut : Tip.SoleTip X (g b).2 := by
    refine ⟨fun t => (g t).2,x,b,y,xy,k,c.snd.mono (i.trans s),rfl,rfl,?_⟩
    intro j v eq
    rcases (m j v).1.2 with ht|ht
    · exact ht
    exact ((no j ht.1 eq).not_gt (l0.trans (m j v).2)).elim
  have sub' : D ⊆ {i ∈ Q | (g i).1 ≤ z} :=
    fun _ t => ⟨below_last (sub t) low,(sub t).2⟩
  apply h.straight_lower ac small kD sub' l0 cut here _ T p
  rintro j mj a ⟨i,v,e⟩
  rcases (m i v).1.2 with rfl|h
  · exact e.symm
  exact (b0 (h.2 ⟨h.1,j,mj,a.trans (m i v).2,e⟩)).elim

theorem PreparedTip.zone (h : PreparedTip J K p L t R A b C f g P Q Y F)
    (low : z < (g b).1) (no : ∀ i ∈ P, (g i).2 = (g b).2 → (g i).1 < z)
    (thin : Graph.Thin T) :
    ∃ X, (∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ X) ∧
      ∀ δ > 0, ∃ G, Clearance (g b).2 X (belowTrace g Q b z) T δ G ∧ G (g b).2 ∉ T := by
  exact h.region.zone h.frame.ranked (h.frame.cut.1.trans h.frame.cut.2) (h.frame.thin _)
    (fun e => first_window h.frame e) (below_compact h.frame z) (Subset.refl _)
    (Eventually.of_forall fun _ => id) low no thin

end
end Tame.Level
end

/-! ## Intrexagon.TipRoom -/
section

/-!
# Choosing the central height band and its free support
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ}
variable {g : ℝ → Strip} {u : Z} {X : Set Z} {w ρ : ℝ}

theorem PreparedTip.room (h : PreparedTip J K p L t R A b C f g P Q Y F) :
    ∃ z w, (g b).1 ∈ Ioo z w ∧
      (∀ s ∈ P, (g s).2 = (g b).2 → (g s).1 < z) ∧
      (∀ s ∈ visits g (Icc A C) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w) ∧
      (∀ᶠ v in 𝓝 (g b).2, ∀ y ∈ Ioo z w, (y,v) ∉ F) := by
  obtain ⟨a,p,y⟩ := h.buffer
  have n := h.frame.closed.isOpen_compl.mem_nhds h.frame.avoid
  rw [← Prod.eta (g b),nhds_prod_eq] at n
  obtain ⟨V,d,U,o,e⟩ := mem_prod_iff.mp n
  obtain ⟨x,r,⟨xb,br⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem d (lt_mem_nhds p))
  have k := dense_iff_exists_between.mp (Tip.free_dense h.frame (g b).2)
  obtain ⟨z,l,xz,zb⟩ := k x _ xb
  obtain ⟨w,q,bw,wr⟩ := k _ r br
  refine ⟨z,w,⟨zb,bw⟩,fun i m v => (y i m v).trans (s (show z ∈ Ioo x r from
    ⟨xz,zb.trans br⟩)).2,?_,?_⟩
  · intro i v m
    rw [closure_Ioo (zb.trans bw).ne] at m
    exact ⟨m.1.lt_of_ne (l _ v.1 v.2).symm,m.2.lt_of_ne (q _ v.1 v.2)⟩
  filter_upwards [o] with u m v j
  exact e (show (v,u) ∈ V ×ˢ U from ⟨(s ⟨xz.trans j.1,j.2.trans wr⟩).1,m⟩)

/-- On a compact side, every visit over the cut except the marked one
lies in an open set of heights. Nearby, the exceptions lie on the tip. -/
theorem tip_disk {D V : Set ℝ} (k : IsCompact D) (c : ContinuousOn g D) (o : IsOpen V)
    (m : (g b).1 ∈ Ioo z w)
    (side : ∀ i ∈ D, i ≠ b → (g i).2 = (g b).2 → (g i).1 ∈ V)
    (tip : ∀ᶠ s in 𝓝[D] b, (g s).2 ∈ X) :
    ∃ ρ > 0, ∀ i ∈ D, (g i).2 ∈ ball (g b).2 ρ →
      (g i).1 ∈ V ∨ ((g i).1 ∈ Ioo z w ∧ (g i).2 ∈ X) := by
  apply Tip.localize k c.snd
  intro i p eq
  by_cases e : i = b
  · subst i
    filter_upwards [tip,(c.fst _ p).eventually (isOpen_Ioo.mem_nhds m)]
      with s x y using Or.inr ⟨y,x⟩
  filter_upwards [(c.fst i p).eventually (o.mem_nhds (side _ p e eq))] with j l using Or.inl l

/-- Lift the planar motion on just the chosen height interval. The two
radius bounds control the tip and the other marks, respectively. -/
theorem lift_tip {E T : Set Z} (c : ContinuousOn g (Icc A C))
    (k : ∀ s ∈ visits g (Icc A C) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w)
    (plan : ∀ γ > 0, ∃ G, Clearance (g b).2 X E T γ G ∧ G (g b).2 ∉ T)
    (safe : ∀ᶠ v in 𝓝 (g b).2, ∀ y ∈ Ioo z w, (y,v) ∉ F) (pa : 0 < a) (pd : 0 < d) :
    ∃ γ ρ G M, Align g (Icc A C) univ (Ioo z w) F (g b).2 γ ρ G M ∧
      0 < γ ∧ γ < a ∧ γ < d ∧ Clearance (g b).2 X E T γ G ∧ G (g b).2 ∉ T := by
  let B := visits g (Icc A C) (g b).2
  let W := {s ∈ B | (g s).1 ∈ closure (Ioo z w)}
  have cp : IsCompact B := visits_compact isCompact_Icc c _
  have v : IsCompact W := cp.of_isClosed_subset
    ((c.fst.mono (fun _ m => (show _ ∈ B from m).1)).preimage_isClosed_of_isClosed
      cp.isClosed isClosed_closure) (fun _ m => m.1)
  obtain ⟨p,ρ,t⟩ := band_window (L := univ) c isCompact_Icc v (fun _ m => m.1)
    (fun _ _ => univ_mem) isOpen_Ioo (fun _ m => k _ m.1 m.2) (fun _ m y => ⟨m,y⟩)
  obtain ⟨r,q,room⟩ := Metric.mem_nhds_iff.mp safe
  obtain ⟨γ,d0,s⟩ := exists_between (lt_min (lt_min t.pos pa) (lt_min q pd))
  obtain ⟨⟨x,y⟩,j,e⟩ := (lt_min_iff.mp s).imp lt_min_iff.mp lt_min_iff.mp
  obtain ⟨G,H,o⟩ := plan _ d0
  obtain ⟨M,p⟩ := t.lift d0 x (fun _ z => room (ball_subset_ball j.le z)) H.approx H.support
  exact ⟨γ,ρ,G,M,p,d0,y,e,H,o⟩

end
end Tame.Level
end

/-! ## Intrexagon.CutShift -/
section

/-!
# Comparisons after moving the central height band
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

def Acts (g : ℝ → Strip) (D : Set ℝ) (M : Strip ≃ₜ Strip) (G : Z ≃ₜ Z) (i : ℝ) :=
  ∀ᶠ s in 𝓝[D] i, (M (g s)).2 = G (g s).2

structure CutShift (g : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ)
    (F : Set Strip) (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip)
    (z w ρ γ : ℝ) (X : Set Z) : Prop where
  lift : Align g (Icc A C) univ (Ioo z w) F (g b).2 γ ρ G M
  positive : 0 < γ
  mark : (g b).1 ∈ Ioo z w
  low : ∀ s ∈ P, (g s).2 = (g b).2 → (g s).1 < z
  first : ∀ i ∈ P, (g i).2 ∈ closedBall (g b).2 γ →
    (g i).1 < z ∨ ((g i).1 ∈ Ioo z w ∧ (g i).2 ∈ X)
  push : Clearance (g b).2 X (belowTrace g Q b z) (ErrorFootprint g P Q) γ G
  miss : G (g b).2 ∉ ErrorFootprint g P Q
  axis : ∀ x : Z, x.2 = 0 → G x = x

variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Tame.Placed.Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a d l r : ℝ}
variable {g : ℝ → Strip} {X : Set Z} {w γ ρ : ℝ}
variable {G : Z ≃ₜ Z}

theorem Acts.here (h : Acts g D M G i) (m : i ∈ D) : (M (g i)).2 = G (g i).2 :=
  h.self_of_nhdsWithin m

theorem Acts.fixed (h : Acts g D M G i) (m : Engulf.Germ G (g i).2)
    (c : ContinuousWithinAt g D i) (y : ∀ x, (M x).1 = x.1) : Still g D M i := by
  filter_upwards [h,c.snd.eventually m] with i e v using Prod.ext (y _) (e.trans v)

theorem CutShift.center (a : CutShift g A b C P Q F G M z w ρ γ X) (n : b ∈ Icc A C) :
    (M (g b)).2 = G (g b).2 :=
  (a.lift.site _ n (mem_ball_self (a.positive.trans a.lift.lt))
    (subset_closure a.mark)).2.2.self_of_nhdsWithin n

theorem CutShift.inside (a : CutShift g A b C P Q F G M z w ρ γ X)
    (v : (M (g i)).2 ∈ closedBall (g b).2 γ) : (g i).2 ∈ closedBall (g b).2 γ := by
  by_cases y : (g i).2 ∈ ball (g b).2 γ
  · exact ball_subset_closedBall y
  rwa [a.lift.outside _ y] at v

theorem CutShift.original (a : CutShift g A b C P Q F G M z w ρ γ X)
    (m : i ∈ Icc A C) (v : (M (g i)).2 ∈ closedBall (g b).2 γ) (y : (g i).1 ∉ Ioo z w)
    (c : ContinuousOn g (Icc A C)) : Still g (Icc A C) M i := by
  have n : (g i).1 ∉ closure (Ioo z w) := fun l =>
    y (a.lift.site i m (closedBall_subset_ball a.lift.lt (a.inside v)) l).2.1
  filter_upwards [(c.fst i m).eventually (isClosed_closure.isOpen_compl.mem_nhds n)]
    with t e using a.lift.off _ (fun k => e (subset_closure k))

theorem CutShift.shared (a : CutShift g A b C P Q F G M z w ρ γ X)
    (m : i ∈ Icc A C) (v : (M (g i)).2 ∈ closedBall (g b).2 γ) (y : (g i).1 ∈ Ioo z w) :
    Acts g (Icc A C) M G i :=
  (a.lift.site i m (closedBall_subset_ball a.lift.lt (a.inside v)) (subset_closure y)).2.2

theorem CutShift.out (a : CutShift g A b C P Q F G M z w ρ γ X)
    (m : i ∈ Icc A C) (v : (M (g i)).2 ∉ closedBall (g b).2 γ)
    (c : ContinuousOn g (Icc A C)) : Still g (Icc A C) M i := by
  have n : (g i).2 ∉ closedBall (g b).2 γ := by
    by_cases p : (g i).2 ∈ ball (g b).2 γ
    · exact (v (ball_subset_closedBall (a.lift.stays.mpr p))).elim
    rwa [a.lift.outside _ p] at v
  filter_upwards [(c.snd i m).eventually (isClosed_closedBall.isOpen_compl.mem_nhds n)]
    with t y using a.lift.outside _ (fun q => y (ball_subset_closedBall q))

def ParallelAt (g : ℝ → Strip) (D : Set ℝ) (M : Strip ≃ₜ Strip) (G : Z ≃ₜ Z) (i j : ℝ) :=
  (Still g D M i ∧ Still g D M j) ∨ (Acts g D M G i ∧ Acts g D M G j)

theorem CutShift.pair (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q)
    (mi : i ∈ P) (mj : j ∈ Q) (l : (g j).1 < (g i).1)
    (eq : (M (g i)).2 = (M (g j)).2) :
    ParallelAt g (Icc A C) M G i j := by
  have xi := h.first mi
  have xj := h.last mj
  have c := h.cont
  by_cases e : (M (g i)).2 ∈ closedBall (g b).2 γ
  · have v : (M (g j)).2 ∈ closedBall (g b).2 γ := eq ▸ e
    rcases a.first i mi (a.inside e) with n|⟨q,k⟩
    · exact Or.inl ⟨a.original xi e (fun x => n.not_gt x.1) c,
        a.original xj v (fun x => (l.trans n).not_gt x.1) c⟩
    have r := a.shared xi e q
    by_cases y : (g j).1 ∈ Ioo z w
    · exact Or.inr ⟨r,a.shared xj v y⟩
    have d : (g j).1 ≤ z := le_of_not_gt fun x => y ⟨x,l.trans q.2⟩
    have j0 := a.original xj v y c
    have c0 := (r.here xi).symm.trans (eq.trans (congrArg Prod.snd (j0.at_point xj)))
    obtain ⟨b,n⟩ := a.push.stays _ k ⟨j,⟨mem_insert_of_mem _ mj,d⟩,c0.symm⟩
    have o : (g i).2 ∈ ErrorFootprint g P Q := ⟨i,⟨mi,j,mj,l,b.symm.trans c0⟩,rfl⟩
    exact Or.inl ⟨r.fixed (n o) (c i xi) a.lift.height,j0⟩
  exact Or.inl ⟨a.out xi e c,a.out xj (eq ▸ e) c⟩

theorem CutShift.survives (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (mb : b ∈ Icc A C) (mi : i ∈ P) (mj : j ∈ Q)
    (l : ((M ∘ g) j).1 < ((M ∘ g) i).1) (eq : ((M ∘ g) i).2 = ((M ∘ g) j).2) :
    (g j).1 < (g i).1 ∧ (g i).2 = (g j).2 ∧
      ((M ∘ g) i).2 ≠ ((M ∘ g) b).2 ∧ ParallelAt g (Icc A C) M G i j := by
  simp only [Function.comp_apply,a.lift.height] at l eq ⊢
  have p := a.pair h mi mj l eq
  have y : (g i).2 = (g j).2 := by
    rcases p with ⟨x,y⟩|⟨x,y⟩
    · rwa [x.at_point (h.first mi),y.at_point (h.last mj)] at eq
    apply G.injective
    rwa [x.here (h.first mi),y.here (h.last mj)] at eq
  refine ⟨l,y,?_,p⟩
  rw [a.center mb]
  intro e
  have err : (g i).2 ∈ ErrorFootprint g P Q := ⟨i,⟨mi,j,mj,l,y⟩,rfl⟩
  by_cases n : (g i).2 = (g b).2
  · have z := a.low i mi n
    rw [a.lift.off _ (fun v => z.not_gt v.1)] at e
    exact a.miss (e ▸ err)
  rcases p with ⟨x,_⟩|⟨x,_⟩
  · rw [x.at_point (h.first mi)] at e
    exact a.miss (e ▸ err)
  rw [x.here (h.first mi)] at e
  exact n (G.injective e)

/-- Both protected tips use the same lift. Only the behavior at the
endpoints of the closed side needs to be supplied. -/
theorem CutShift.make (h : MarkedRanks g A b C P Q) (off : (g b).2.2 ≠ 0)
    (near : insert b P ∈ 𝓝[closure P] b)
    (side : ∀ i ∈ closure P, i ≠ b → (g i).2 = (g b).2 → i ∈ P)
    (m : (g b).1 ∈ Ioo z w) (low : ∀ i ∈ P, (g i).2 = (g b).2 → (g i).1 < z)
    (k : ∀ s ∈ visits g (Icc A C) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w)
    (tip : ∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ X)
    (plan : ∀ γ > 0, ∃ G, Clearance (g b).2 X (belowTrace g Q b z) (ErrorFootprint g P Q) γ G ∧
      G (g b).2 ∉ ErrorFootprint g P Q)
    (safe : ∀ᶠ v in 𝓝 (g b).2, ∀ y ∈ Ioo z w, (y,v) ∉ F) (pd : 0 < d) :
    ∃ G M ρ γ, CutShift g A b C P Q F G M z w ρ γ X ∧ γ < d := by
  have sub := closure_minimal h.tk.first isClosed_Icc
  have cp := isCompact_Icc.of_isClosed_subset isClosed_closure sub
  obtain ⟨l,a,first⟩ := tip_disk (V := Iio z) cp (h.tk.cont.mono sub) isOpen_Iio m
    (fun i v n e => low _ (side i v n e) e) (tip.filter_mono (nhdsWithin_le_of_mem near))
  obtain ⟨γ,ρ,G,M,p,d0,y,e,H,o⟩ := lift_tip h.tk.cont k plan safe a (lt_min (abs_pos.mpr off) pd)
  obtain ⟨s,t⟩ := lt_min_iff.mp e
  refine ⟨G,M,ρ,γ,⟨p,d0,m,low,fun _ v a => first _ (subset_closure v)
    (closedBall_subset_ball y a),H,o,?_⟩,t⟩
  intro x u
  apply H.support
  rw [Prod.dist_eq,Real.dist_eq (x := x.2),u,zero_sub,abs_neg]
  exact s.le.trans (le_max_right _ _)

theorem shift_exists (h : PreparedTip J K p L t R A b C f g P Q Y F)
    (pos : 0 < δ) :
    ∃ G M z w ρ γ X, CutShift g A b C P Q F G M z w ρ γ X ∧ G (g t).2 = (g t).2 ∧ Stack.Small M δ := by
  obtain ⟨z,w,m,low,k,safe⟩ := h.room
  obtain ⟨X,tip,plan⟩ := h.zone m.1 low h.weak.small
  obtain ⟨_,_,_,e,_⟩ := (Tip.intervals h.frame).1
  have sub := closure_minimal (subset_insert b P) (show IsClosed (insert b P) by rw [e]; exact isClosed_Icc)
  obtain ⟨G,M,ρ,γ,s,r⟩ := CutShift.make h.frame.ranked h.off (mem_of_superset self_mem_nhdsWithin sub)
    (fun _ v n _ => (sub v).resolve_left n) m low k tip plan safe
    (lt_min (half_pos pos) (dist_pos.mpr h.apart))
  obtain ⟨x,y⟩ := lt_min_iff.mp r
  exact ⟨G,M,_,_,_,_,X,s,s.push.support _ y.le,s.lift.size pos x.le⟩

end
end Tame.Clear
end

/-! ## Intrexagon.Framed -/
section

/-!
# Cone clearance in arbitrary homeomorphic coordinates
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {D T : Set Z} {s t δ : ℝ} {u : Z}
  {x : Strip} {M : Strip ≃ₜ Strip}
variable {P Q : Set ℝ} {i j b e : ℝ} {G : Z ≃ₜ Z}

theorem ParallelAt.planar (h : ParallelAt f I M G i j) :
    ∃ H, Acts f I M H i ∧ Acts f I M H j := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨Homeomorph.refl _,a.mono (fun _ m => congrArg Prod.snd m),b.mono (fun _ m => congrArg Prod.snd m)⟩
  exact ⟨_,a,b⟩

theorem ParallelAt.framed (h : ParallelAt f I M G i j) (c : PairCone f I i j) :
    Framed (M ∘ f) I i j := by
  obtain ⟨J,m,n,w⟩ := c.framed
  obtain ⟨H,k,l⟩ := h.planar
  refine ⟨H.symm.trans J,m,n,?_⟩
  have g : ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (j,i), (M (f w.1)).2 = H (f w.1).2 ∧
      (M (f w.2)).2 = H (f w.2).2 := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk l k
  filter_upwards [g,w] with x y r
  simp only [Missing,Function.comp_apply,Homeomorph.trans_apply,y.1,y.2,Homeomorph.symm_apply_apply]
  exact r

theorem thin_map (h : Graph.Thin T) (G : Z ≃ₜ Z) : Graph.Thin (G '' T) := by
  obtain ⟨A,c,y⟩ := h
  refine ⟨fun i => G '' A i,fun i => ⟨(c i).1.image G.continuous,?_⟩,?_⟩
  · apply isTotallyDisconnected_of_image G.symm.continuous.continuousOn G.symm.injective
    simpa only [image_image,Homeomorph.symm_apply_apply,image_id'] using (c i).2
  exact (image_mono y).trans (by rw [image_iUnion])

/-- At every surviving conflict both germs were fixed or both followed the
same horizontal motion. The fixed case alone also covers rigid repairs. -/
theorem parallel_errors (h : Pieces f I P Q) (q : WeakErrors f I P Q)
    (axis : ∀ x : Z, x.2 = 0 → G x = x)
    (old : ∀ i ∈ P, ∀ j ∈ Q, ((M ∘ f) j).1 < ((M ∘ f) i).1 →
      ((M ∘ f) i).2 = ((M ∘ f) j).2 →
      (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧ ParallelAt f I M G i j) :
    FramedErrors (M ∘ f) I P Q := by
  have inc : ErrorFootprint (M ∘ f) P Q ⊆ ErrorFootprint f P Q ∪ G '' ErrorFootprint f P Q := by
    rintro _ ⟨i,⟨m,j,n,l,e⟩,rfl⟩
    obtain ⟨x,y,p⟩ := old i m j n l e
    have old : (f i).2 ∈ ErrorFootprint f P Q := ⟨i,⟨m,j,n,x,y⟩,rfl⟩
    rcases p with ⟨c,_⟩|⟨c,_⟩
    · left
      change (M (f i)).2 ∈ ErrorFootprint f P Q
      rwa [c.at_point (h.first m)]
    exact Or.inr ⟨_,old,(c.here (h.first m)).symm⟩
  obtain ⟨H,k,s⟩ := thin_join q.small (thin_map q.small G)
  refine ⟨⟨H,k,inc.trans s⟩,?_,?_⟩
  · intro i m j n l e
    obtain ⟨x,y,p⟩ := old i m j n l e
    exact p.framed (q.cones _ m _ n x y)
  intro u e zero
  have y := inc e
  rcases y with v|⟨v,m,rfl⟩
  · exact q.off _ v zero
  exact q.off _ m ((congrArg Prod.snd (G.injective (axis _ zero))).symm.trans zero)

end
end Tame.Clear
end

/-! ## Intrexagon.FreeMiddle -/
section

/-!
# Clearing all residual errors off both cut projections
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {f g : ℝ → Strip} {L l t r R a b d i j e s δ : ℝ} {u v : Z} {M : Strip ≃ₜ Strip}
  {m : Mode}

theorem middle_disjoint (L l r R : ℝ) : Disjoint (Ioo l r) (wings L l r R) :=
  disjoint_left.mpr fun _ a b => b.elim (fun y => a.1.not_gt y.2) (fun y => a.2.not_gt y.1)

theorem PairFrame.cuts (h : PairFrame f L l r R) :
    l ∈ Icc L R ∧ r ∈ Icc L R :=
  ⟨h.middle (left_mem_Icc.mpr h.gap.le),h.middle (right_mem_Icc.mpr h.gap.le)⟩

theorem PairFrame.joints (h : PairFrame f L l r R) :
    ∀ x ∈ ({l,r} : Set ℝ), x ∈ closure (Ioo l r) ∩ closure (wings L l r R) := by
  rw [closure_Ioo h.gap.ne,wings,closure_union,closure_Ico h.left.ne,closure_Ioc h.right.ne]
  rintro x (e|e)
  · subst x
    exact ⟨left_mem_Icc.mpr h.gap.le,.inl (right_mem_Icc.mpr h.left.le)⟩
  rw [mem_singleton_iff] at e
  subst x
  exact ⟨right_mem_Icc.mpr h.gap.le,.inr (left_mem_Icc.mpr h.right.le)⟩

theorem middle_ranks (n : u ∉ ({(f l).2,(f r).2} : Set Z)) :
    StableRank f (Icc L R) (Ioo l r) u ∧ StableRank f (Icc L R) (wings L l r R) u := by
  obtain ⟨a,b⟩ := interval_ranks (s := L) (t := R) (f := f) (b := l)
    (show u ≠ (f l).2 from fun x => n (Or.inl x))
  obtain ⟨c,d⟩ := interval_ranks (s := L) (t := R) (f := f) (b := r)
    (show u ≠ (f r).2 from fun x => n (Or.inr x))
  constructor
  · intro i m
    filter_upwards [self_mem_nhdsWithin,b i m,c i m] with j w v z
    exact ⟨fun t => ⟨(v.mp ⟨t.1,w.2⟩).1,(z.mp ⟨w.1,t.2⟩).2⟩,
      fun t => ⟨(v.mpr ⟨t.1,m.1.2⟩).1,(z.mpr ⟨m.1.1,t.2⟩).2⟩⟩
  intro i m
  filter_upwards [a i m,d i m] with j v z using or_congr v z

theorem PairFrame.framed (h : PairFrame f L l r R)
    (w : FramedErrors f (Icc L R) (Ioo l r) (wings L l r R))
    (cl : (f l).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R))
    (cr : (f r).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) : OpenLow f L l r R := by
  let X : Set Z := {(f l).2,(f r).2}
  have dis : Disjoint (ErrorFootprint f (Ioo l r) (wings L l r R)) X :=
    disjoint_left.mpr fun _ h m => m.elim (fun e => cl (e ▸ h))
      (fun e => cr ((mem_singleton_iff.mp e) ▸ h))
  exact w.clear_away h.whole h.pieces (middle_disjoint _ _ _ _)
    h.thin isClosed_empty ((finite_singleton _).insert _) dis (fun _ n => middle_ranks n)
    (fun _ _ _ _ m => m.elim)

theorem PairFrame.clear (h : PairFrame f L l r R)
    (w : WeakErrors f (Icc L R) (Ioo l r) (wings L l r R))
    (cl : (f l).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R))
    (cr : (f r).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) : OpenLow f L l r R := by
  exact h.framed w.framed cl cr

theorem OpenLow.seq (a : ∀ ε > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M ε ∧
    OpenLow (M ∘ f) L l r R) : OpenLow f L l r R := by
  intro δ pos
  obtain ⟨M,v,s,h⟩ := a _ (half_pos pos)
  obtain ⟨N,w,y,_,o,q⟩ := h _ (half_pos pos)
  exact ⟨M.trans N,v.trans w,small_pair s y,fun _ m => m.elim,o,q⟩

end
end Tame.Level
end

/-! ## Intrexagon.MiddleData -/
section

/-!
# Residual ordinary data for the two cuts
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {f g : ℝ → Strip} {L l t r R a b d i j e s p δ : ℝ} {I : Set ℝ} {u v : Z}
  {M : Strip ≃ₜ Strip} {J : Camera} {K : Knot} {m : Mode}

def SignedMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R : ℝ) :=
  ClearsSigned J K p m (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R) ∅

structure MiddleData (J : Camera) (K : Knot) (p L l t r R : ℝ) (f : ℝ → Strip) : Prop where
  target : Target J K p L t R
  survey : OrdinaryBase J K p
  dust : Graph.CleanPlane J K p
  frame : PairFrame f L l r R
  traces : Traced J K p f (Icc L R) (Ioo l r) (wings L l r R)

def OriginalOver (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (I : Set ℝ) (u : Z) :=
  ∀ i ∈ I, (f i).2 = u ∨ proj J K p i = u → f =ᶠ[𝓝[I] i] Chord.image J K p

structure PreparedPair (J : Camera) (K : Knot) (p L l t r R : ℝ) (f : ℝ → Strip) : Prop
    extends MiddleData J K p L l t r R f where
  cuts : ∀ i ∈ ({l,r} : Set ℝ), f i = Chord.image J K p i
  read : ∀ i ∈ ({l,r} : Set ℝ), ordinate J K p i ≠ 0 →
    OriginalOver J K p f (Icc L R) (proj J K p i)

theorem Target.pair (h : Target J K p L t R) (v : Survey J K p t m)
    (s : Split J K p) (a : L < l) (b : l < r) (c : r < R) :
    PairFrame (Chord.image J K p) L l r R :=
  ⟨a,b,c,(h.track v.reg.v).cont,(h.track v.reg.v).inj,s.thin (h.rp.trans h.pl) h.live⟩

theorem MiddleData.weak (h : MiddleData J K p L l t r R f) :
    WeakErrors f (Icc L R) (Ioo l r) (wings L l r R) :=
  h.traces.errors h.frame.pieces h.dust.sparse

theorem MiddleData.finished (h : MiddleData J K p L l t r R f)
    (c : ∀ i ∈ ({l,r} : Set ℝ), (f i).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) :
    OpenLow f L l r R :=
  h.frame.clear h.weak (c l (Or.inl rfl)) (c r (Or.inr rfl))

theorem PreparedPair.signed (h : PreparedPair J K p L l t r R f)
    (c : i ∈ ({l,r} : Set ℝ)) (z : ordinate J K p i = 0) :
    (f i).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R) :=
  fun y => h.weak.off _ y ((congrArg (fun x : Strip => x.2.2) (h.cuts i c)).trans z)

theorem SignedMiddle.straight (sg : SignedMiddle J K p .straight L l r R)
    (h : PairFrame (Chord.image J K p) L l r R) : OpenLow (Chord.image J K p) L l r R := by
  intro δ pos
  obtain ⟨M,a,s,k,u,g⟩ := ClearsSigned.line sg pos
  exact ⟨M,a,s,k,u,g _ _ Subset.rfl h.thin⟩

theorem WeakMiddle.contact (w : WeakMiddle J K p .plane L l r R)
    (h : PairFrame (Chord.image J K p) L l r R) (t0 : Target J K p L t R)
    (c : Cleared M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      {y | Signed .plane y} ∅ δ)
    (k : Protects J K p .plane (Ioo l r) (wings L l r R) M (Chord.image J K p)) :
    Traced J K p (M ∘ Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R) := by
  intro i mi j mj lt e
  obtain ⟨ei,ej,off⟩ := c.remains i mi j mj lt e
  simp only [Function.comp_apply,ei,ej] at lt e
  have x := h.pieces.first mi
  have y := h.pieces.last mj
  have b : Bond J K p j i := ⟨t0.live j y,t0.live i x,e.symm,lt⟩
  have n : ¬ Signed .plane (ordinate J K p i) := off
  obtain ⟨u,v⟩ := k i mi j mj b n
  have z : OnlyWeak J K p .plane j i := mj.elim ((w i mi).1 j) ((w i mi).2 j)
  have same (a) : SameView J K p (Chord.image J K p) (Icc L R) a :=
    Eventually.of_forall fun _ => rfl
  exact ⟨b,fun e => n (.inl e),z (fun s => n s.1) b,(same i).map (h.cont i x) u,
    (same j).map (h.cont j y) v⟩

theorem ordinary_read (h : PairFrame (Chord.image J K p) L l r R)
    (s : Stack.Small M δ)
    (a : StillAway J K p .plane (Chord.image J K p) (Icc L R) δ M)
    (nz : δ+δ < |u.2|) :
    OriginalOver J K p (M ∘ Chord.image J K p) (Icc L R) u := by
  intro i mi e
  have g : δ < |ordinate J K p i| := by
    have n : δ + δ < |u.2| := nz
    have pos := (dist_nonneg (x := M 0) (y := (0 : Strip))).trans_lt (s _)
    rcases e with y|y
    · have e' := s (Chord.image J K p i)
      rw [Prod.dist_eq,max_lt_iff] at e'
      have w := e'.2
      change (M (Chord.image J K p i)).2 = u at y
      rw [y,Prod.dist_eq,max_lt_iff] at w
      have z := w.2
      rw [Real.dist_eq] at z
      have near : |u.2 - ordinate J K p i| < δ := z
      have v := abs_add_le (u.2 - ordinate J K p i) (ordinate J K p i)
      rw [sub_add_cancel] at v
      linarith
    rw [← y] at n
    change δ+δ < |ordinate J K p i| at n
    linarith
  exact (h.cont i mi).eventually (a rfl i mi g)

theorem SignedMiddle.prepare (sg : SignedMiddle J K p .plane L l r R)
    (w : WeakMiddle J K p .plane L l r R)
    (h : PairFrame (Chord.image J K p) L l r R) (a : Target J K p L t R)
    (v : Survey J K p t .plane) (sp : Graph.CleanPlane J K p) (pos : 0 < δ) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
      PreparedPair J K p L l t r R (M ∘ Chord.image J K p) := by
  let size (x : ℝ) := if x = 0 then (1:ℝ) else |x| / 3
  have p0 (x) : 0 < size x := by
    unfold size
    split
    · exact one_pos
    positivity
  let k := ordinate J K p
  let ε := min δ (min (size (k l)) (size (k r)))
  have pε : 0 < ε := lt_min pos (lt_min (p0 _) (p0 _))
  obtain ⟨M,g,y,z⟩ := sg ε pε
  have ord := w.contact h a g y
  refine ⟨M,g.appr,fun x => (g.short x).trans_le (min_le_left _ _),
    ⟨a,v.base,sp,h.moved (g.thin _ _ Subset.rfl h.thin),ord⟩,?_,?_⟩
  · intro i e
    exact g.lock (fun _ m => signed_plane m) i (h.joints _ e).1 (h.joints _ e).2
  intro i e n
  apply ordinary_read h g.short z
  have low : ε ≤ size (k i) := by
    rcases e with e|e
    · rw [e]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [mem_singleton_iff.mp e]; exact (min_le_right _ _).trans (min_le_right _ _)
  change ε ≤ if ordinate J K p i = 0 then 1 else |ordinate J K p i|/3 at low
  rw [ite_eq_right n] at low
  change ε+ε < |ordinate J K p i|
  linarith

def FinishMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) :=
  m = .plane → ∀ f, PreparedPair J K p L l t r R f → OpenLow f L l r R

theorem SignedMiddle.finish (sg : SignedMiddle J K p m L l r R)
    (w : WeakMiddle J K p m L l r R)
    (a : Target J K p L t R) (v : Survey J K p t m) (s : Split J K p) (d : Dust J K p m)
    (ll : L < l) (lt : l < t) (tr : t < r) (rr : r < R)
    (u : FinishMiddle J K p m L l t r R) : Inward J K p L l t r R := by
  have h := a.pair v s ll (lt.trans tr) rr
  refine (h.movable ?_).inward lt tr
  cases m with
  | straight => exact sg.straight h
  | plane =>
    apply OpenLow.seq
    intro δ pos
    obtain ⟨M,b,k,y⟩ := sg.prepare w h a v (d rfl) pos
    exact ⟨M,b,k,u rfl _ y⟩

theorem FinishMiddle.on_line (x : ordinate J K p l = 0) (y : ordinate J K p r = 0) :
    FinishMiddle J K p m L l t r R := by
  intro _ f h
  apply h.finished
  intro i e
  apply h.signed e
  rcases e with z|z
  · rwa [z]
  rwa [mem_singleton_iff.mp z]

end
end Tame.Level
end

/-! ## Intrexagon.PairEject -/
section

/-!
# Finite removals on either fiber of a two-cut interval

Only the cut at the center of the support has to be reserved. At every
other hit of this fiber both ranks are locally constant, even when
the outer rank consists of two components. The closed fixed set allows
the other cut and a whole neighborhood of its projection to be protected.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q D B W V : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

/-- The marked time is the only joint on its fiber. -/
structure SingleJoint (f : ℝ → Strip) (L l r R b : ℝ) : Prop where
  mem : b ∈ Icc L R
  only : ∀ i ∈ ({l,r} : Set ℝ), (f i).2 = (f b).2 → i = b

theorem PairFrame.single (h : PairFrame f L l r R)
    (d : (f l).2 ≠ (f r).2) (c : b ∈ ({l,r} : Set ℝ)) : SingleJoint f L l r R b := by
  rcases c with c|c
  · subst b
    refine ⟨h.cuts.1,?_⟩
    rintro i (e|e) u
    · exact e
    exact (d (u.symm.trans (congrArg (fun s => (f s).2) (mem_singleton_iff.mp e)))).elim
  rw [mem_singleton_iff] at c
  subst b
  refine ⟨h.cuts.2,?_⟩
  rintro i (e|e) u
  · subst i
    exact (d u).elim
  exact mem_singleton_iff.mp e

theorem PairFrame.rank_at (_h : PairFrame f L l r R) (m : i ∈ Icc L R)
    (nl : i ≠ l) (nr : i ≠ r) :
    ∀ᶠ j in 𝓝[Icc L R] i, (j ∈ Ioo l r ↔ i ∈ Ioo l r) ∧
      (j ∈ wings L l r R ↔ i ∈ wings L l r R) := by
  have a := split_stable (show SplitAt L l R (Ico L l) (Ioc l R) from .inl ⟨rfl,rfl⟩) m nl
  have c := split_stable (show SplitAt L r R (Ico L r) (Ioc r R) from .inl ⟨rfl,rfl⟩) m nr
  filter_upwards [self_mem_nhdsWithin,a,c] with j w v z
  exact ⟨⟨fun t => ⟨(v.2.mp ⟨t.1,w.2⟩).1,(z.1.mp ⟨w.1,t.2⟩).2⟩,
    fun t => ⟨(v.2.mpr ⟨t.1,m.2⟩).1,(z.1.mpr ⟨m.1,t.2⟩).2⟩⟩,or_congr v.1 z.2⟩

theorem SingleJoint.uniform (s : SingleJoint f L l r R b)
    (h : PairFrame f L l r R) (g : WeakErrors f (Icc L R) (Ioo l r) (wings L l r R)) :
    AwayUniform f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) b (f b).2 := by
  apply away_adverse h.pieces (middle_disjoint _ _ _ _) g
  intro i e n
  have ne : i ∉ ({l,r} : Set ℝ) := fun v => n (s.only _ v e.2)
  exact h.rank_at e.1 (fun v => ne (.inl v)) (fun v => ne (.inr v))

/-- This form of the support condition persists under composition. -/
def ColumnFree (F : Set Strip) (u : Z) : Prop :=
  ∀ x : Strip, x.2 = u → x ∉ F

theorem ColumnFree.free (h : ColumnFree F u) : Tame.Clear.Free f I F u :=
  fun _ m => h _ m.2

abbrev PairEjection (f : ℝ → Strip) (L l r R : ℝ) (F : Set Strip)
    (u : Z) (B : Set ℝ) (M : Strip ≃ₜ Strip) :=
  Eject f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F u B M

theorem MiddleData.ejected (h : MiddleData J K p L l t r R f)
    (e : PairEjection f L l r R F u B M) : MiddleData J K p L l t r R (M ∘ f) :=
  ⟨h.target,h.survey,h.dust,h.frame.moved e.thin,h.traces.ejected h.frame.pieces e⟩

theorem SingleJoint.ejected (s : SingleJoint f L l r R b)
    (h : PairFrame f L l r R) (e : PairEjection f L l r R F (f b).2 B M)
    (n : M (f b) = f b) : SingleJoint (M ∘ f) L l r R b := by
  refine ⟨s.mem,?_⟩
  intro i m z
  have k : i ∈ Icc L R := m.elim (fun a => a.symm ▸ h.cuts.1)
    (fun a => (mem_singleton_iff.mp a).symm ▸ h.cuts.2)
  simp only [Function.comp_apply,n] at z
  exact s.only _ m (e.visits (show i ∈ visits (M ∘ f) (Icc L R) (f b).2 from ⟨k,z⟩)).2

def RemovableAt (f : ℝ → Strip) (I : Set ℝ) (b : ℝ) (B : Set ℝ) :=
  ∀ i ∈ B, i ∈ visits f I (f b).2 → ∃ V ∈ 𝓝 i, CanEject f I V b (f b).2

theorem MiddleData.removable_cover (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (v : RemovableAt f (Icc L R) b B) :
    ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B := by
  intro i m y
  obtain ⟨V,n,z,U,T,res⟩ := v i m y
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  exact ⟨V,n,res.available z s.mem h.frame.whole h.frame.cont h.frame.inj
    h.frame.thin sm (s.uniform h.frame h.weak)⟩

theorem MiddleData.eject_compact (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (cf : IsClosed F) (fr : ColumnFree F (f b).2)
    (k : IsCompact B) (loc : ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 →
      ∃ V ∈ 𝓝 i, CanEject f (Icc L R) V b (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ PairEjection f L l r R F (f b).2 B M ∧ Still f (Icc L R) M b := by
  exact (h.removable_cover s loc).start h.frame.pieces h.frame.thin cf fr.free k pos

end
end Tame.Level
end

/-! ## Intrexagon.PairExhaust -/
section

/-!
# Exhausting weakly removable visits

The fixed set for the next step includes the images of all compact
groups already dealt with, and also the points originally outside a
shrinking disk. This prevents spurious new visits in the limit, without
requiring that infinite unions of support bands be closed.

Exhaust the open union of all neighborhoods on which a removal is available. This also
covers prescribed sets which are neither open nor closed.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

def RigidPairs (f : ℝ → Strip) (I : Set ℝ) (S : ℝ → ℝ → Prop) (M : Strip ≃ₜ Strip) :=
  ∀ i ∈ I, ∀ j ∈ I, S i j → (M (f i)).2 = (M (f j)).2 →
    Still f I M i ∧ Still f I M j

structure Horizontal (F : Set Strip) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F

variable {S : ℝ → ℝ → Prop}

structure Restorable (f : ℝ → Strip) (I : Set ℝ) (S : ℝ → ℝ → Prop) (F : Set Strip)
    (u : Z) (M : Strip ≃ₜ Strip) : Prop extends Horizontal F M where
  thin : ∀ v, Thin (M ∘ f) I v
  restore : ∀ ε > 0, ∃ N, Horizontal F N ∧ OutsideAgree M N u ε ∧ (∀ v, Thin (N ∘ f) I v) ∧ RigidPairs f I S N

theorem Restorable.rigid (a : Restorable f I S F u M)
    (mi : i ∈ I) (mj : j ∈ I) (s : S i j)
    (e : (M (f i)).2 = (M (f j)).2) (n : (M (f i)).2 ≠ u) (c : ContinuousOn f I) :
    Still f I M i ∧ Still f I M j := by
  obtain ⟨ε,q,v⟩ := exists_between (dist_pos.mpr n)
  obtain ⟨N,_,agree,_,r⟩ := a.restore ε q
  have x := agree.local _ v
  have y := agree.local (f j) (by rwa [← e])
  obtain ⟨si,sj⟩ := r _ mi _ mj s (by rw [← x.self_of_nhds,← y.self_of_nhds,e])
  exact ⟨((c _ mi).eventually x).and si |>.mono fun _ h => h.1.trans h.2,
    ((c _ mj).eventually y).and sj |>.mono fun _ h => h.1.trans h.2⟩

structure Exhausted (f : ℝ → Strip) (I P Q : Set ℝ) (b : ℝ) (F : Set Strip)
    (B : Set ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  thin : ∀ v, Thin (M ∘ f) I v
  center : M (f b) = f b
  fiber : ∀ i ∈ I, (M (f i)).2 = (f b).2 → (f i).2 = (f b).2 ∧ i ∉ B
  kept : ∀ i ∈ I, ∀ j ∈ I, adverse f P Q i j →
    (M (f i)).2 = (M (f j)).2 → (M (f i)).2 ≠ (f b).2 →
      Still f I M i ∧ Still f I M j

def heldTimes (f : ℝ → Strip) (I : Set ℝ) (u : Z) (B : Set ℝ) (d : ℝ) :=
  (I ∩ B) ∪ (I ∩ f ⁻¹' wall u d)

theorem held_compact (c : ContinuousOn f I) (a : IsCompact I) (k : IsCompact B) :
    IsCompact (heldTimes f I u B δ) :=
  (a.inter k).union (a.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed a.isClosed (wall_closed u δ)) inter_subset_left)

theorem held_mono {s : ℝ} (inc : B ⊆ D) (k : δ ≤ s) :
    heldTimes f I u B s ⊆ heldTimes f I u D δ := by
  rintro x (m|m)
  · exact .inl ⟨m.1,inc m.2⟩
  exact .inr ⟨m.1,fun v => m.2 (ball_subset_ball k v)⟩

theorem held_miss {S : ℝ → ℝ → Prop}
    (q : Eject f I S F u B M) (pos : 0 < δ) :
    ColumnFree ((M ∘ f) '' heldTimes f I u B δ) u := by
  rintro _ e ⟨i,m,rfl⟩
  have m0 : i ∈ I := m.elim And.left And.left
  obtain ⟨a,t⟩ := q.removes i m0 e
  have y : (f i).2 = u := (congrArg Prod.snd (t.at_point m0)).symm.trans e
  exact m.elim (fun b => a b.2) (fun b => b.2 (show (f i).2 ∈ ball u δ by
    rw [y]; exact mem_ball_self pos))

def AnchoredStep (f : ℝ → Strip) (I : Set ℝ) (u : Z) (B : Set ℝ)
    (d : ℝ) (M N : Strip ≃ₜ Strip) :=
  (∀ x, (M x).2 ∉ ball u d → N x = M x) ∧
  ∀ i ∈ heldTimes f I u B d, N (f i) = M (f i)

variable {E : Set Strip} {X : Set ℝ}

/-- Protect the already cleared times and everything outside the new disk. -/
theorem reserved_clear_step (c : ContinuousOn f (Icc L R))
    (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f b).2)
    (k : IsCompact B) (o : IsCompact D) (v : ReservedCover f (Icc L R) P Q b X E D)
    (e : Eject f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 B M) (a : Stays f (Icc L R) M X)
    (pos : 0 < δ) (pε : 0 < ε) :
    ∃ N, Stack.Small N ε ∧ Eject f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 (B ∪ D) (M.trans N) ∧
      Stays f (Icc L R) (M.trans N) X ∧ AnchoredStep f (Icc L R) (f b).2 B δ M (M.trans N) := by
  let A := heldTimes f (Icc L R) (f b).2 B δ
  let G := F ∪ wall (f b).2 δ ∪ (M ∘ f) '' A
  have cg : IsClosed G := by
    have z : A ⊆ Icc L R := union_subset inter_subset_left inter_subset_left
    exact (cf.union (wall_closed _ _)).union ((held_compact c isCompact_Icc k
      (u := (f b).2) (δ := δ)).image_of_continuousOn
      (M.continuous.comp_continuousOn (c.mono z))).isClosed
  have fg : Clear.Free (M ∘ f) (Icc L R) G (f b).2 := by
    rintro x y ((m|m)|m)
    · exact free_follows fr e x y m
    · exact m (show ((M ∘ f) x).2 ∈ ball (f b).2 δ by rw [y.2]; exact mem_ball_self pos)
    exact held_miss e pos _ y.2 m
  obtain ⟨N,sm,w,j⟩ := v.compact c isCompact_Icc o e a cg fg pε
  have sub : F ∪ E ⊆ G ∪ E := union_subset_union (fun _ m => .inl (.inl m)) Subset.rfl
  exact ⟨N,sm,e.trans (w.restrict sub),a.trans j,fun _ m => w.fixed (.inl (.inl (.inr m))),
    fun _ m => w.fixed (.inl (.inr (mem_image_of_mem _ m)))⟩

/-- The same limit and the same finite approximations serve all ranks.
Only the two sets P and Q, the reserved germs X and the fixed set E vary. -/
theorem reserved_clear_exhaustion (c : ContinuousOn f (Icc L R)) (thin : ∀ u, Thin f (Icc L R) u)
    (s : b ∈ X ∧ X ⊆ Icc L R) (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f b).2)
    (cover : ReservedCover f (Icc L R) P Q b X E B) :
    ∃ M, Exhausted f (Icc L R) P Q b (F ∪ E) B M ∧
      (∀ i ∈ X, M (f i) = f i) ∧
      Restorable f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 M := by
  let O := {i | ∃ W ∈ 𝓝 i, ReservedAt f (Icc L R) P Q b X E W}
  have op : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro i ⟨W,n,a⟩
    exact mem_of_superset (mem_interior_iff_mem_nhds.mpr n |> isOpen_interior.mem_nhds)
      fun _ y => ⟨W,mem_interior_iff_mem_nhds.mp y,a⟩
  let := op.locallyCompactSpace
  let U : ℕ → Set ℝ
    | 0 => ∅
    | n+1 => Subtype.val '' compactCovering O n
  have inc : Monotone U := by
    apply monotone_nat_of_le_succ
    rintro (_|n)
    · exact empty_subset _
    exact image_mono (compactCovering_subset O (Nat.le_succ n))
  have k : ∀ n, IsCompact (U n) := by
    rintro (_|n)
    · exact isCompact_empty
    exact (isCompact_compactCovering O n).image continuous_subtype_val
  have v (n : ℕ) : ReservedCover f (Icc L R) P Q b X E (U (n+1)) := by
    rintro _ ⟨i,_,rfl⟩ _
    exact i.property
  obtain ⟨d,dec,pos,tend⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let V (n : ℕ) (M : Strip ≃ₜ Strip) :=
    Eject f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 (U n) M ∧ Stays f (Icc L R) M X
  let link n := AnchoredStep f (Icc L R) (f b).2 (U n) (d n)
  have base : V 0 (Homeomorph.refl _) := by
    exact ⟨Eject.refl thin _ _ _ (fun _ _ => notMem_empty _),
      fun _ _ => Eventually.of_forall fun _ => rfl⟩
  obtain ⟨A,M,_,all,rel,ct⟩ := PL.convergent_moves V link base (by
    intro n G m ε pe
    obtain ⟨N,z,w,a,q⟩ := reserved_clear_step c cf fr (k n) (k (n+1)) (v n) m.1 m.2 (pos n) pe
    rw [union_eq_self_of_subset_left (inc (Nat.le_succ n))] at w
    exact ⟨N,z,⟨w,a⟩,q⟩)
  have agree (n) : OutsideAgree M (A n) (f b).2 (d n) := by
    apply OutsideAgree.symm
    intro x m
    symm
    apply fixed_limit ct
    intro j le e
    apply (rel j).1
    rw [e]
    exact fun z => m (ball_subset_ball (dec.antitone le) z)
  have held (i) (n) (m : i ∈ heldTimes f (Icc L R) (f b).2 (U n) (d n)) :
      M (f i) = A n (f i) :=
    fixed_limit ct (fun j l _ => (rel j).2 i (held_mono (inc l) (dec.antitone l) m))
  have fiber (i) (mi : i ∈ Icc L R) (e : (M (f i)).2 = (f b).2) :
      (f i).2 = (f b).2 ∧ i ∉ B := by
    have miss (n) : i ∉ heldTimes f (Icc L R) (f b).2 (U n) (d n) := by
      intro y
      exact held_miss (all n).1 (pos n) _ e ⟨i,y,(held i n y).symm⟩
    have eq : (f i).2 = (f b).2 := by
      by_contra q
      obtain ⟨n,g⟩ := (tend.eventually (gt_mem_nhds (dist_pos.mpr q))).exists
      exact miss n (.inr ⟨mi,fun a => g.not_gt a⟩)
    refine ⟨eq,fun m => ?_⟩
    let x : O := ⟨i,cover i m ⟨mi,eq⟩⟩
    obtain ⟨n,h⟩ := exists_mem_compactCovering x
    exact miss (n+1) (.inl ⟨mi,x,h,rfl⟩)
  have heldX (i) (m : i ∈ X) : M (f i) = f i := tendsto_nhds_unique (PL.eval_limit ct _)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (((all n).2 i m).at_point (s.2 m)).symm))
  have res : Restorable f (Icc L R) (adverse f P Q) (F ∪ E) (f b).2 M := by
    refine ⟨⟨PL.Made.limit (fun n => (all n).1.approx) ct
      (OutsideAgree.settles agree tend),?_,?_⟩,?_,?_⟩
    · intro x
      exact tendsto_nhds_unique (PL.eval_limit ct x).fst_nhds
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((all n).1.height x).symm))
    · intro x m
      exact tendsto_nhds_unique (PL.eval_limit ct x)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((all n).1.fixed m).symm))
    · intro v
      by_cases e : v = (f b).2
      · subst v
        exact (thin _).of_subset ordConnected_Icc (fun i m y => (fiber i m y).1)
      obtain ⟨n,l⟩ := (tend.eventually (gt_mem_nhds (dist_pos.mpr e))).exists
      refine ((all n).1.thin _).of_subset ordConnected_Icc ?_
      intro i m y
      have p : M (f i) ∈ wall (f b).2 (d n) :=
        not_lt.mpr (l.le.trans_eq (congrArg (dist · (f b).2) y.symm))
      exact (congrArg Prod.snd (agree n p)).symm.trans y
    intro ε pε
    obtain ⟨n,low⟩ := (tend.eventually (gt_mem_nhds pε)).exists
    have v := (all n).1
    exact ⟨A n,⟨v.approx,v.height,v.fixed⟩,(agree n).mono low.le,v.thin,v.keeps⟩
  exact ⟨M,⟨res.approx,res.height,res.fixed,res.thin,heldX b s.1,fiber,
    fun _ mi _ mj lt eq ne => res.rigid mi mj lt eq ne c⟩,heldX,res⟩

theorem MiddleData.exhaust_cover (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f b).2)
    (v : ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) b F B M ∧
      Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f b).2 M := by
  obtain ⟨M,e,_,a⟩ := Tame.Level.reserved_clear_exhaustion h.frame.cont h.frame.thin
    ⟨rfl,singleton_subset_iff.mpr s.mem⟩ cf fr v
  rw [union_empty] at e a
  exact ⟨M,e,a⟩

theorem MiddleData.eject_exhaustion (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (cf : IsClosed F) (fr : ColumnFree F (f b).2)
    (U : ℕ → Set ℝ) (_u0 : U 0 = ∅) (_inc : Monotone U) (_k : ∀ n, IsCompact (U n))
    (v : ∀ n, RemovableAt f (Icc L R) b (U n)) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) b F (⋃ n, U n) M := by
  have localCover : RemovableAt f (Icc L R) b (⋃ n, U n) := by
    rintro i m h
    obtain ⟨n,y⟩ := mem_iUnion.mp m
    exact v n i y h
  obtain ⟨M,e,_⟩ := h.exhaust_cover s cf fr.free (h.removable_cover s localCover)
  exact ⟨M,e⟩

end
end Tame.Level
end

/-! ## Intrexagon.LocalRepairs -/
section

/-!
# Locality of the repair problem at distinct cuts

A local answer is allowed to move the projection of the cut. At any
given final projection the composition of two disjoint repairs agrees
in a neighborhood of the whole fiber with one of the answers.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

variable {A : Strip ≃ₜ Strip}

structure Repair (f : ℝ → Strip) (I P Q : Set ℝ) (b δ : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id (wall (f b).2 δ)
  thin : ∀ v, Thin (M ∘ f) I v
  frame : FramedErrors (M ∘ f) I P Q
  clear : ((M ∘ f) b).2 ∉ ErrorFootprint (M ∘ f) P Q

def Repairable (f : ℝ → Strip) (L l r R b : ℝ) :=
  ∀ δ > 0, ∃ M, Repair f (Icc L R) (Ioo l r) (wings L l r R) b δ M

theorem MiddleData.repair_clear (h : MiddleData J K p L l t r R f)
    (n : (f b).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) : Repairable f L l r R b :=
  fun _ _ => ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => rfl,fun _ _ => rfl,h.frame.thin,h.weak.framed,n⟩

def SameColumn (A M : Strip ≃ₜ Strip) (u : Z) : Prop :=
  ∀ x : Strip, (A x).2 = u → A =ᶠ[𝓝 x] M

theorem supported_last (h : EqOn N id (wall v δ)) (n : u ∉ closedBall v δ) :
    SameColumn (M.trans N) M u := by
  intro x e
  have y : (N (M x)).2 ∉ closedBall v δ := e.symm ▸ n
  filter_upwards [((M.trans N).continuous.snd.tendsto x).eventually
    (isClosed_closedBall.isOpen_compl.mem_nhds y)] with z k
  apply N.injective
  exact h (show N (M z) ∈ wall v δ from fun a => k (ball_subset_closedBall a))

theorem supported_commute (a : EqOn M id (wall u δ)) (b : EqOn N id (wall v δ))
    (d : Disjoint (closedBall u δ) (closedBall v δ)) : M.trans N = N.trans M := by
  have h : Equiv.Perm.Disjoint N.toEquiv M.toEquiv := by
    intro x
    by_cases y : x.2 ∈ ball v δ
    · exact .inr (a (fun m => disjoint_left.mp d (ball_subset_closedBall m) (ball_subset_closedBall y)))
    exact .inl (b y)
  ext x : 1
  exact Equiv.congr_fun h.commute.eq x

theorem SameColumn.here (e : SameColumn A M u) {x} (k : (A x).2 = u) :
    A x = M x := (e _ k).self_of_nhds

theorem SameColumn.errors (e : SameColumn A M u) (k : u ∈ ErrorFootprint (A ∘ f) P Q) :
    u ∈ ErrorFootprint (M ∘ f) P Q := by
  obtain ⟨i,⟨a,j,b,h,t⟩,m⟩ := k
  have x := e.here m
  have y := e.here (t.symm.trans m)
  simp only [Function.comp_apply,x,y] at h t m
  exact ⟨i,⟨a,j,b,h,t⟩,m⟩

theorem SameColumn.cone (e : SameColumn A M u)
    (c : ContinuousOn f I) (mi : i ∈ I) (mj : j ∈ I)
    (p : (A (f i)).2 = u) (q : (A (f j)).2 = u)
    (h : Framed (M ∘ f) I i j) : Framed (A ∘ f) I i j := by
  obtain ⟨H,m,pos,y⟩ := h
  refine ⟨H,m,pos,?_⟩
  rw [nhdsWithin_prod_eq] at y ⊢
  filter_upwards [Filter.Eventually.prod_mk ((c j mj).eventually (e _ q))
    ((c i mi).eventually (e _ p)),y] with x w g
  simpa only [Clear.Missing,Function.comp_apply,w.1,w.2] using g

theorem SameColumn.branch (a : EqOn M id (wall u δ)) (b : EqOn N id (wall v δ))
    (d : Disjoint (closedBall u δ) (closedBall v δ)) (z) :
    SameColumn (M.trans N) M z ∨ SameColumn (M.trans N) N z := by
  by_cases k : z ∈ closedBall v δ
  · right
    rw [supported_commute a b d]
    exact supported_last a (disjoint_left.mp d.symm k)
  exact .inl (supported_last b k)

theorem frame_branch (k : Pieces f I P Q)
    (s : ∀ z, SameColumn A M z ∨ SameColumn A N z)
    (m : FramedErrors (M ∘ f) I P Q) (n : FramedErrors (N ∘ f) I P Q) :
    FramedErrors (A ∘ f) I P Q := by
  have inc (u) (h : u ∈ ErrorFootprint (A ∘ f) P Q) :
      u ∈ ErrorFootprint (M ∘ f) P Q ∪ ErrorFootprint (N ∘ f) P Q :=
    (s u).imp (fun a => a.errors h) (fun a => a.errors h)
  obtain ⟨K,o,g⟩ := thin_join m.small n.small
  refine ⟨⟨K,o,fun _ h => g (inc _ h)⟩,?_,fun u h => (inc _ h).elim (m.off u) (n.off u)⟩
  intro i a j b l e
  have z (G : Strip ≃ₜ Strip) (y : SameColumn A G (A (f i)).2)
      (w : FramedErrors (G ∘ f) I P Q) : Framed (A ∘ f) I i j := by
    have x := y.here (x := f i) rfl
    have r := y.here e.symm
    refine y.cone k.cont (k.first a) (k.last b) rfl e.symm (w.cones _ a _ b ?_ ?_)
    · simpa only [Function.comp_apply,x,r] using l
    simpa only [Function.comp_apply,x,r] using e
  exact (s _).elim (fun y => z M y m) (fun y => z N y n)

theorem thin_branch (d : OrdConnected I)
    (s : ∀ z, SameColumn A M z ∨ SameColumn A N z)
    (m : ∀ v, Thin (M ∘ f) I v) (n : ∀ v, Thin (N ∘ f) I v) :
    ∀ v, Thin (A ∘ f) I v := by
  intro v
  rcases s v with a|a
  · exact (m v).of_subset d fun _ _ e => (congrArg Prod.snd (a.here e)).symm.trans e
  exact (n v).of_subset d fun _ _ e => (congrArg Prod.snd (a.here e)).symm.trans e

theorem Repair.first (m : Repair f I P Q b δ M) (n : Repair f I P Q c δ N)
    (d : Disjoint (closedBall (f b).2 δ) (closedBall (f c).2 δ)) (p : 0 < δ) :
    ((M.trans N ∘ f) b).2 ∉ ErrorFootprint (M.trans N ∘ f) P Q := by
  have v := (wall_invariant m.fixed (f b)).mpr (mem_ball_self p)
  have w := disjoint_left.mp d (ball_subset_closedBall v)
  have u : N (M (f b)) = M (f b) := n.fixed (fun y => w (ball_subset_closedBall y))
  intro k
  have y : (N (M (f b))).2 ∉ closedBall (f c).2 δ := by rwa [u]
  have a := (supported_last (M := M) n.fixed y).errors k
  rw [u] at a
  exact m.clear a

theorem PairFrame.of_repairs (h : PairFrame f L l r R) (d : (f l).2 ≠ (f r).2)
    (a : Repairable f L l r R l) (b : Repairable f L l r R r) : OpenLow f L l r R := by
  apply OpenLow.seq
  intro ε pe
  obtain ⟨δ,p,q⟩ := exists_between (half_pos (lt_min pe (dist_pos.mpr d)))
  obtain ⟨M,m⟩ := a δ p
  obtain ⟨N,n⟩ := b δ p
  have u := (lt_min_iff.mp (show δ+δ < min ε (dist (f l).2 (f r).2) by linarith))
  have sep : Disjoint (closedBall (f l).2 δ) (closedBall (f r).2 δ) := by
    apply disjoint_left.mpr
    intro z v w
    exact u.2.not_ge ((dist_triangle_left _ _ _).trans (add_le_add
      (mem_closedBall.mp v) (mem_closedBall.mp w)))
  have s := SameColumn.branch m.fixed n.fixed sep
  have k := h.moved (thin_branch ordConnected_Icc s m.thin n.thin)
  refine ⟨M.trans N,m.approx.trans n.approx,?_,
    k.framed (frame_branch h.pieces s m.frame n.frame) (m.first n sep p) ?_⟩
  · intro x
    by_cases y : x.2 ∈ ball (f l).2 δ
    · have v := (wall_invariant m.fixed x).mpr y
      have r : N (M x) = M x := n.fixed (fun w => disjoint_left.mp sep
        (ball_subset_closedBall v) (ball_subset_closedBall w))
      rw [Homeomorph.trans_apply,r]
      exact (wall_small m.fixed m.height p x).trans u.1
    rw [Homeomorph.trans_apply,show M x = x from m.fixed y]
    exact (wall_small n.fixed n.height p x).trans u.1
  rw [supported_commute m.fixed n.fixed sep]
  exact n.first m sep.symm p

end
end Tame.Level
end

/-! ## Intrexagon.BelowEject -/
section

/-! # A weak contact can be ejected on either side of the marked height -/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf Chord Tame.Placed Support Level
noncomputable section
variable {L b R p i : ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot}

theorem can_weak_below (l : L < R) (c : ContinuousOn f (Icc L R))
    (h : b ∈ Icc L R) (k : i ∈ Icc L R) (ne : i ≠ b)
    (eq : (f i).2 = (f b).2) (q : Graph.SparsePlane J K p)
    (a : OrdinaryContact J K p f (Icc L R) b i) :
    ∃ B ∈ 𝓝 i, CanEject f (Icc L R) B b (f b).2 := by
  obtain ⟨H,m,z,e⟩ := a.patch
  rw [nhdsWithin_prod_eq] at e
  obtain ⟨S,s,T,t,v⟩ := mem_prod_iff.mp e
  obtain ⟨x,y,_,d,w,g⟩ := Tip.window l h (eventually_mem_set.mpr t)
  obtain ⟨x',y',_,d',w',g'⟩ := Tip.window l k (eventually_mem_set.mpr s)
  refine can_of_windows (H := H.trans (Homeomorph.neg Z)) c isCompact_Icc d w h
    isCompact_Icc d' w' k ne eq q z ?_
  intro j mj r mr
  obtain ⟨u,n⟩ := v (show (r,j) ∈ S ×ˢ T from ⟨g' r mr,g j mj⟩)
  refine ⟨?_,fun z => z ▸ n z.symm⟩
  change -(H (f j).2).2 - -(H (f r).2).2 ≤ m * |-(H (f j).2).1 - -(H (f r).2).1|
  rwa [neg_sub_neg,neg_sub_neg]

end
end Tame.Clear
end

/-! ## Intrexagon.HighExcursion -/
section

/-!
# A positive excursion cannot run along a nonhorizontal line
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d u k x l r h : ℝ} {s : Bool} {m : Mode} {g : ℝ → ℝ}

theorem excursion_window (cg : Continuous g) (e : g a = 0) (n : g b ≤ 0)
    (x0 : x ∈ Ioo a b) (g0 : 0 < g x) :
    ∃ l r, a ≤ l ∧ l < r ∧ r ≤ b ∧ g l = 0 ∧ g r = 0 ∧ ∀ y ∈ Ioo l r, 0 < g y := by
  have z := isClosed_eq cg (continuous_const (y := (0:ℝ)))
  obtain ⟨l,⟨⟨al,lx⟩,gl⟩,last⟩ := (isCompact_Icc.inter_right z).exists_isGreatest
    (show (Icc a x ∩ {y | g y = 0}).Nonempty from ⟨a,⟨le_rfl,x0.1.le⟩,e⟩)
  obtain ⟨r,⟨⟨xr,rb⟩,gr⟩,first⟩ := (isCompact_Icc.inter_right z).exists_isLeast
    (show (Icc x b ∩ {y | g y = 0}).Nonempty from
      (intermediate_value_Icc' x0.2.le cg.continuousOn (show (0:ℝ) ∈ Icc (g b) (g x)
        from ⟨n,g0.le⟩)).imp fun _ m => m)
  have ll : l < x := lx.lt_of_ne (by rintro rfl; exact g0.ne' gl)
  refine ⟨l,r,al,ll.trans_le xr,rb,gl,gr,?_⟩
  intro y my
  by_contra! w
  rcases le_total y x with v|v
  · obtain ⟨u,⟨yu,ux⟩,gu⟩ := intermediate_value_Icc v cg.continuousOn
      (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨w,g0.le⟩)
    exact (my.1.trans_le yu).not_ge (last ⟨⟨(al.trans my.1.le).trans yu,ux⟩,gu⟩)
  obtain ⟨u,⟨xu,uy⟩,gu⟩ := intermediate_value_Icc' v cg.continuousOn
    (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨w,g0.le⟩)
  exact (uy.trans_lt my.2).not_ge (first ⟨⟨xu,uy.trans (my.2.le.trans rb)⟩,gu⟩)

theorem excursion_off (v : Survey J K p t m)
    (live : ∀ y ∈ Icc h t, front J K p y) (short : t < h+1)
    (e : ordinate J K p h = k) (n : ordinate J K p t ≠ k)
    (w : orients s (level J K p k) t ≤ 0)
    (x0 : x ∈ Ioo h t) (g0 : 0 < orients s (level J K p k) x) :
    ∃ y ∈ Ioo h t, 0 < orients s (level J K p k) y ∧
      Chord.t (proj J K p h) (proj J K p y) (proj J K p t) ≠ 0 := by
  have ht := x0.1.trans x0.2
  have z := (orients_zero s _ h).mpr ((live h (left_mem_Icc.mpr ht.le)).level_iff.mpr e)
  have cg : Continuous (orients s (level J K p k)) := by
    have cc : Continuous (level J K p k) := continuous_signal _ _ _
    cases s <;> first | exact cc | exact cc.neg
  obtain ⟨l,r,hl,lr,rt,gl,gr,pos⟩ := excursion_window cg z w x0 g0
  by_contra! all
  let A := proj J K p h
  let B := proj J K p t
  have ne : A.2 ≠ B.2 := e.trans_ne n.symm
  have off : (A-B).2 ≠ 0 := sub_ne_zero.mpr ne
  have nz : A-B ≠ 0 := fun y => off (congrArg Prod.snd y)
  have o (y) (my : y ∈ Ioo l r) : Chord.t A (proj J K p y) B = 0 :=
    all y ⟨hl.trans_lt my.1,my.2.trans_le rt⟩ (pos y my)
  have cf (y) (my : y ∈ Icc l r) := live y (Icc_subset_Icc hl rt my)
  have on (y) (my : y ∈ Icc l r) : Chord.t A (proj J K p y) B = 0 := by
    have c := (line_continuous A B).continuousAt.comp (view_ct (cf y my))
    by_contra n'
    obtain ⟨u,a,g⟩ := (Frequently.and_eventually
      (show ∃ᶠ u in 𝓝 y, u ∈ Ioo l r from mem_closure_iff_frequently.mp
        (by rwa [closure_Ioo lr.ne])) (c.eventually_ne n')).exists
    exact g (o u a)
  have inj := line_inj (U := B) (v.reg.lines v.list) nz (fun v => (off v).elim) lr
    (rt.trans_lt (short.trans_le (add_le_add_left hl _))) cf on
  have at0 (y) (my : y ∈ Icc l r) (d : orients s (level J K p k) y = 0) :
      proj J K p y = A :=
    same_on_line (on _ my) (((cf y my).level_iff.mp ((orients_zero _ _ _).mp d)).trans e.symm) ne
  have ml := left_mem_Icc.mpr lr.le
  have mr := right_mem_Icc.mpr lr.le
  exact lr.ne (inj ml mr ((at0 _ ml gl).trans (at0 _ mr gr).symm))

end
end Tame.Level
end

/-! ## Intrexagon.ReverseCrossing -/
section

/-!
# Interleaving with a departure on the far side of a level
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i u x L l r R h : ℝ} {s : Bool} {P : Set ℝ}

theorem Interlace.hit_with (w : Interlace J K p a b c d)
    (v : Regular J K p t .straight) (mx : x ∈ Ioo a c)
    (dir : Allowed (level J K p (ordinate J K p b)) d b (ordinate J K p x - ordinate J K p b))
    (off : Chord.t (proj J K p b) (proj J K p x) (proj J K p c) ≠ 0)
    (last : Permits J K p .straight a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  have z : Allowed (level J K p (ordinate J K p b)) d b (proj J K p x - proj J K p b).2 := dir
  have l := v.multi rfl
  have u := w.second
  obtain ⟨U,o,f⟩ := combine (P := Fixed J K p d b) (A := proj J K p x - proj J K p b)
    (B := proj J K p b - proj J K p c) (Or.inl ((allowed_near z).mono fun _ r =>
      l.1.fixed l.2 u.low u.high u.same u.lt.ne rfl r))
  have room : Room J K p a c (proj J K p b - proj J K p c) :=
    Permits.room last v w.first
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  have fx := w.live x ⟨mx.1.le,(mx.2.trans cd).le⟩
  exact interleave ab bc cd dp pa mx.1 mx.2 w.first.low u.high fx w.first.high u.low
    w.first.lt u.lt u.same off o f (Or.inl room)

theorem Interlace.reverse_hit (w : Interlace J K p a b c d)
    (v : Regular J K p t .straight) (mx : x ∈ Ioo c d)
    (dir : Allowed (level J K p (ordinate J K p c)) a c (ordinate J K p x - ordinate J K p c))
    (off : Chord.t (proj J K p c) (proj J K p x) (proj J K p b) ≠ 0)
    (last : Allowed (level J K p (ordinate J K p b)) d b (ordinate J K p c - ordinate J K p b)) :
    Minor.HasCertificate K := by
  apply Minor.HasCertificate.back
  apply w.reverse.hit_with v.back
    (show backwards x ∈ Ioo (backwards d) (backwards b) from
      ⟨sub_lt_sub_left mx.2 _,sub_lt_sub_left (w.order.jk.trans mx.1) _⟩)
  · rw [back_ordinate,back_ordinate]
    exact reverse_allowed dir
  · simpa only [proj,alt,back_ray] using off
  refine Or.inr ⟨Or.inr rfl,?_⟩
  simp only [back_ordinate]
  exact reverse_allowed last

theorem Stable.sign_of_level (h₀ : Stable J K p L t R)
    (mi : i ∈ Icc L R) (ne : ordinate J K p i ≠ 0) :
    Allowed (signal J K p) t l (ordinate J K p i) := by
  have v := (h₀.live _ mi).pos
  have z : ordinate J K p i = alt J K p i * signal J K p i := rfl
  have cg := continuous_signal J K p
  rcases ne.lt_or_gt with n|n
  · have b : signal J K p i < 0 := lt_of_not_ge fun x =>
      n.not_ge (z.symm ▸ mul_nonneg v.le x)
    exact Or.inr ⟨n,Or.inl ((plus_neg _ _).mpr
      ((h₀.share _ mi).2 ((cg.continuousAt.eventually (gt_mem_nhds b)).frequently)))⟩
  have b : 0 < signal J K p i := lt_of_not_ge fun x =>
    n.not_ge (z.symm ▸ mul_nonpos_of_nonneg_of_nonpos v.le x)
  exact Or.inl ⟨n,Or.inl ((h₀.share _ mi).1
    ((cg.continuousAt.eventually (lt_mem_nhds b)).frequently))⟩

theorem Stable.far_side (r0 : Stable J K p L t R)
    (v : Survey J K p t .straight) (w : Interlace J K p a l h t) (la : L ≤ a)
    (n : ordinate J K p h ≠ 0) (init : Initial (orients s (level J K p (ordinate J K p h))) h t)
    (stop : orients s (level J K p (ordinate J K p h)) t ≤ 0) :
    ¬ Access J K p (ordinate J K p h) s a h := by
  intro y
  have z := chosen_zero v.reg.v
  have vl := w.second.on.symm.trans z
  have lh := la.trans (w.order.ij.trans w.order.jk).le
  have ht := w.order.kl
  obtain ⟨x,mx,u⟩ := init.2 t (right_mem_Ioc.mpr ht) init.1
  obtain ⟨i,mi,pos,e⟩ := excursion_off v (r0.walk lh r0.tr.le)
    (r0.small lh r0.tr.le) rfl (z.trans_ne n.symm) stop mx u
  have fi := r0.live i ⟨lh.trans mi.1.le,mi.2.le.trans r0.tr.le⟩
  apply v.absent
  refine w.reverse_hit v.reg mi (allowed_excursion fi pos y) ?_ ?_
  · rw [← w.second.same]
    exact e
  rw [vl,level_zero,sub_zero]
  exact r0.sign_of_level ⟨lh,(ht.trans r0.tr).le⟩ n

end
end Tame.Level
end

/-! ## Intrexagon.UpperSide -/
section

/-!
# The missing sign at a highest left return
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j u k x L l r R h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ}

theorem initial_restrict (z : Initial (orients s g) h r) (tr : t ≤ r)
    (gap : NonflatGap g h t) : Initial (orients s g) h t := by
  obtain ⟨i,m,n⟩ := gap
  exact ⟨⟨i,m,mt (orients_zero _ _ _).mp n⟩,fun j y => z.2 _ ⟨y.1,y.2.trans tr⟩⟩

theorem gap_before_level (v : front J K p t) (ht : h < t)
    (n : ordinate J K p t ≠ k) : NonflatGap (level J K p k) h t := by
  have nz : level J K p k t ≠ 0 := fun x => n (v.level_iff.mp x)
  have w := (continuous_signal (layer J k) K p).continuousAt.eventually_ne nz
  exact ((show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo h t from Ioo_mem_nhdsLT ht).and
    (w.filter_mono nhdsWithin_le_nhds)).exists

theorem zero_access (b0 : t ∈ bothSet (signal J K p)) (e : ordinate J K p l = 0) :
    CompletePair J K p m t l := by
  right
  rw [e,level_zero]
  exact ⟨Or.inl rfl,Or.inl b0.2.1,Or.inl ((plus_neg _ _).mpr b0.2.2)⟩

theorem flat_denies (z : Flat g a) (v : Flat g h) : ¬ Far (orients s g) a h := by
  cases s with
  | true => exact not_or.mpr ⟨(flat_iff.mp z).1,(flat_iff.mp v).2⟩
  | false => exact not_or.mpr ⟨(flat_iff.mp z.neg).1,(flat_iff.mp v.neg).2⟩

theorem UpperCut.on (b : UpperCut J K p L l t) (v : Chosen J K p t) :
    ordinate J K p l = 0 := b.bond.on.symm.trans (chosen_zero v)

theorem UpperCut.before (b : UpperCut J K p L l t) (w : Stable J K p L t R)
    (v : Survey J K p t m) (ma : a ∈ Icc L l) (mh : h ∈ Ioo l t)
    (f : Bond J K p a h) (sg : Signed m k) (y : ordinate J K p h = k)
    (one : k = 0 → t ∈ bothSet (signal J K p))
    (init : Initial (orients s (level J K p k)) h t) :
    ¬ Access J K p k s a h := by
  have al := ma.2.lt_of_ne (by
    rintro rfl
    exact f.lt.not_ge (b.top h ⟨mh.1,mh.2.le⟩ (f.same.symm.trans b.bond.same.symm)).le)
  have vl := b.on w.v
  have il := w.interlace ma.1 al mh.1 mh.2 w.tr.le f b.bond
  by_cases e : k = 0
  · rw [e] at sg y one init ⊢
    have z : Shared J K p a l h t 0 m := ⟨il,sg,vl,y,t,by rw [layer_zero]; exact w.v⟩
    obtain ⟨x,m,p⟩ := init.2 t (right_mem_Ioc.mpr mh.2) init.1
    exact fun u => v.absent (z.occurs (zero_access (one rfl) vl) u
      ⟨mh.1.trans m.1,m.2⟩ p)
  subst k
  obtain rfl := sg.resolve_left e
  rcases le_or_gt (orients s (level J K p (ordinate J K p h)) t) 0 with n|pos
  · exact w.far_side v il ma.1 e init n
  have guard0 : BPair J K p .straight l t := by
    rcases b.guard with g|g
    · exact ⟨mh.1.trans mh.2,Or.inl g⟩
    have x := g h ⟨ma.1.trans_lt (al.trans mh.1),mh.2⟩
    exact (e (by change alt J K p h * signal J K p h = 0; rw [x,mul_zero])).elim
  intro a0
  apply toward_other v w.toTarget guard0 w.tr.le ma mh f (.inr rfl) rfl
    (vl.trans_ne (Ne.symm e))
  rw [vl,← chosen_zero w.v]
  exact allowed_excursion w.v.front pos a0

end
end Tame.Level
end

/-! ## Intrexagon.TwinsSetup -/
section

/-!
# Simultaneous highest cuts and the first sign after each early block
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j u k x L l r R h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ}

structure Twins (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) : Prop where
  st : Stable J K p L t R
  sur : Survey J K p t m
  noF : Missing (StraddleF J K p m) L t R
  noB : Missing (StraddleB J K p m) L t R
  ll : L < l
  lt : l < t
  tr : t < r
  rr : r < R
  left : UpperCut J K p L l t
  right : UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t)

theorem Twins.back (w : Twins J K p m L l t r R) :
    Twins J K.back (-p) m (backwards R) (backwards r) (backwards t) (backwards l)
      (backwards L) := by
  refine ⟨w.st.back,w.sur.back,?_,?_,back_order w.rr,back_order w.tr,
    back_order w.lt,back_order w.ll,w.right,?_⟩
  · intro i mi j mj e
    exact w.noB _ (reverse_ioc mj) _ (reverse_ico mi)
      (by simpa only [StraddleF,back_twice,neg_neg] using e)
  · intro i mi j mj e
    exact w.noF _ (reverse_ioc mj) _ (reverse_ico mi)
      (by simpa only [back_twice,neg_neg] using e.back)
  simpa only [back_twice,neg_neg,back_back] using w.left

theorem Twins.gap (w : Twins J K p m L l t r R) (mh : h ∈ Ioo l t)
    (one : k = 0 → t ∈ bothSet (signal J K p)) :
    NonflatGap (level J K p k) h r := by
  by_cases e : k = 0
  · rw [e,level_zero]
    exact gap_at (fun f => f.not_both (one e)) mh.2 w.tr
  exact ⟨t,⟨mh.2,w.tr⟩,fun y =>
    e ((((w.st.live t ⟨w.st.lt.le,w.st.tr.le⟩).level_iff.mp y).symm).trans (chosen_zero w.st.v))⟩

theorem Twins.left_test (w : Twins J K p m L l t r R) (mh : h ∈ Ioo l t)
    (sg : Signed m k) (y : ordinate J K p h = k) (one : k = 0 → t ∈ bothSet (signal J K p))
    (init : Initial (orients s (level J K p k)) h r)
    (ma : a ∈ Icc L l) (f : Bond J K p a h) :
    ¬ Access J K p k s a h := by
  by_cases gap : NonflatGap (level J K p k) h t
  · exact w.left.before w.st w.sur ma mh f sg y one (initial_restrict init w.tr.le gap)
  have ft := w.st.live t ⟨w.st.lt.le,w.st.tr.le⟩
  have e : k = 0 := (by_contra fun ne =>
    gap (gap_before_level ft mh.2 ((chosen_zero w.st.v).trans_ne (Ne.symm ne))))
  rw [e,level_zero] at gap
  have all := (w.st.lside h mh.2).resolve_left gap
  rw [Access,e,level_zero]
  exact flat_denies (w.st.flat_left all _ ⟨ma.1,ma.2.trans_lt w.lt⟩)
    (w.st.flat_left all _ ⟨(w.ll.trans mh.1).le,mh.2⟩)

theorem force_back (init : Initial (orients s (level J K p k)) h r)
    (rj : r ≤ j) (sg : Signed m k) (f : Bond J K p j h) (e : ordinate J K p h = k)
    (a : Access J K p k s j h) : StraddleB J K p m h j := by
  apply f.act e sg
  cases s with
  | true => exact .inl ⟨extend_initial init rj,a⟩
  | false => exact .inr ⟨extend_initial init rj,a⟩

theorem Twins.test (w : Twins J K p m L l t r R) (mh : h ∈ Ioo l t)
    (sg : Signed m k) (y : ordinate J K p h = k) (one : k = 0 → t ∈ bothSet (signal J K p))
    (init : Initial (orients s (level J K p k)) h r)
    (ma : a ∈ Icc L l ∪ Icc r R) (f : Bond J K p a h) :
    ¬ Access J K p k s a h := by
  rcases ma with x|x
  · exact w.left_test mh sg y one init x f
  exact fun g => w.noB _ ⟨(w.ll.trans mh.1).le,mh.2⟩ _ ⟨w.tr.trans_le x.1,x.2⟩
    (force_back init x.1 sg f y g)

end
end Tame.Level
end

/-! ## Intrexagon.TwinChoice -/
section

/-!
# Connected groups at a fixed level admit a common direction
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j u k x q L l r R h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ} {T P Q : Set ℝ}
open Flow

theorem Twins.avoid_center (w : Twins J K p m L l t r R)
    (one : t ∈ bothSet (signal J K p)) (ma : a ∈ Icc L l ∪ Icc r R) :
    ¬ Bond J K p a t := by
  intro b
  have c : CompletePair J K p m a t :=
    Or.inr ⟨Or.inl (chosen_zero w.st.v),by
      rw [chosen_zero w.st.v,level_zero]
      exact full_of_both one⟩
  have n := c.hard b w.st.v
  exact ma.elim (fun x => w.st.left _ ⟨x.1,x.2.trans_lt w.lt⟩ n)
    (fun x => w.st.right _ ⟨w.tr.trans_le x.1,x.2⟩ n)

theorem Twins.left_group (w : Twins J K p m L l t r R)
    (sub : T ⊆ Ioo l t) (con : IsPreconnected T)
    (sg : Signed m k) (y : ∀ i ∈ T, ordinate J K p i = k)
    (one : k = 0 → t ∈ bothSet (signal J K p)) :
    ∃ s, MissingSign J K p k s T (Icc L l ∪ Icc r R) := by
  have z (i) (mi : i ∈ T) : level J K p k i = 0 :=
    (w.st.live i ⟨(w.ll.trans (sub mi).1).le,((sub mi).2.trans w.st.tr).le⟩).level_iff.mpr (y _ mi)
  have choose : ∃ s, ∀ i ∈ T, Initial (orients s (level J K p k)) i r := by
    rcases level_initial con z (fun _ mi => w.gap (sub mi) one) with a|a
    · exact ⟨true,a⟩
    exact ⟨false,a⟩
  obtain ⟨s,a⟩ := choose
  exact ⟨s,fun _ mi _ => w.test (sub mi) sg (y _ mi) one (a _ mi)⟩

theorem both_turn (z : t ∈ bothSet (signal J K p)) :
    backwards t ∈ bothSet (signal J K.back (-p)) :=
  ⟨by rw [back_signal,z.1],back_plus z.2.1,back_minus z.2.2⟩

theorem Twins.right_group (w : Twins J K p m L l t r R)
    (sub : T ⊆ Ioo t r) (con : IsPreconnected T)
    (sg : Signed m k) (y : ∀ i ∈ T, ordinate J K p i = k)
    (one : k = 0 → t ∈ bothSet (signal J K p)) :
    ∃ s, MissingSign J K p k s T (Icc L l ∪ Icc r R) := by
  have v : backwards '' T ⊆ Ioo (backwards r) (backwards t) := by
    rintro _ ⟨i,m,rfl⟩
    exact ⟨sub_lt_sub_left (sub m).2 _,sub_lt_sub_left (sub m).1 _⟩
  have z (i) (mi : i ∈ backwards '' T) : ordinate J K.back (-p) i = k := by
    obtain ⟨j,mj,rfl⟩ := mi
    rw [back_ordinate,y _ mj]
  obtain ⟨s,u⟩ := w.back.left_group v
    (con.image backwards (continuous_const.sub continuous_id).continuousOn) sg z (fun e => both_turn (one e))
  refine ⟨s,?_⟩
  intro i mi j mj a g
  apply u (backwards i) (mem_image_of_mem _ mi) (backwards j) _ a.back g.back
  exact mj.symm.imp (fun q => ⟨sub_le_sub_left q.2 _,sub_le_sub_left q.1 _⟩)
    (fun q => ⟨sub_le_sub_left q.2 _,sub_le_sub_left q.1 _⟩)

theorem closed_wings : closure (wings L l r R) ⊆ Icc L l ∪ Icc r R :=
  closure_minimal (union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self)
    (isClosed_Icc.union isClosed_Icc)

theorem Twins.choose (w : Twins J K p m L l t r R)
    (sub : P ⊆ Ioo l r) (out : Q ⊆ wings L l r R)
    (sg : Signed m k) (one : k = 0 → t ∈ bothSet (signal J K p))
    (err : T ⊆ conflicts (Chord.image J K p) P Q)
    (con : IsPreconnected T) (y : ∀ i ∈ T, ordinate J K p i = k) :
    chosenSign J K p k T Q := by
  have s : closure Q ⊆ Icc L l ∪ Icc r R := (closure_mono out).trans closed_wings
  have miss : t ∉ T := by
    intro u
    obtain ⟨_,a,m,z,e⟩ := err u
    have ma := s (subset_closure m)
    have l0 : L ≤ l := w.ll.le
    have r0 : r ≤ R := w.rr.le
    have bound : a ∈ Icc L R :=
      ma.elim (fun h => ⟨h.1,h.2.trans (w.lt.trans w.st.tr).le⟩)
        (fun h => ⟨(w.st.lt.trans w.tr).le.trans h.1,h.2⟩)
    exact w.avoid_center (one ((y _ u).symm.trans (chosen_zero w.st.v))) ma
      ⟨w.st.live _ bound,w.st.v.front,e.symm,z⟩
  have sign : ∃ s, MissingSign J K p k s T (Icc L l ∪ Icc r R) := by
    by_cases q : ∀ i ∈ T, i < t
    · exact w.left_group (fun i m => ⟨(sub (err m).1).1,q _ m⟩) con sg y one
    push Not at q
    obtain ⟨u,n,le⟩ := q
    exact w.right_group (fun i m => ⟨lt_of_not_ge (fun l => miss (con.ordConnected.out m n ⟨l,le⟩)),
      (sub (err m).1).2⟩) con sg y one
  obtain ⟨z,h⟩ := sign
  exact sign_choice ⟨z,fun _ m _ w => h _ m _ (s w)⟩

end
end Tame.Level
end

/-! ## Intrexagon.SignedChoices -/
section

/-!
# A single signed motion for a family of higher marks
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j u k x r h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ} {T P Q : Set ℝ}
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {δ : ℝ}

def HighChoices (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ) :=
  ∀ T ⊆ conflicts (Chord.image J K p) P Q, IsPreconnected T →
    ∀ k, Signed m k → (∀ i ∈ T, ordinate J K p i = k) → chosenSign J K p k T Q

def RankSpace (J : Camera) (K : Knot) (p : ℝ) (I P Q : Set ℝ) :=
  Pieces (Chord.image J K p) I P Q ∧ (∀ i ∈ I, front J K p i) ∧ (∀ i ∈ P, i ∉ closure Q)

theorem HighChoices.groups (c : HighChoices J K p m P Q)
    (b0 : RankSpace J K p I P Q) :
    groupSigns (Chord.image J K p) (tests (Chord.image J K p) P Q) (marked J K p m P Q) := by
  obtain ⟨tk,v,y⟩ := b0
  have low (j) (mj : j ∈ closure Q) := v j (closure_minimal tk.last tk.comp.isClosed mj)
  cases m with
  | straight =>
    have s : byLevel J K p P Q := fun _ sub con k => c _ sub con k (Or.inr rfl)
    have g := tk.signs (fun _ a => y _ a.1) (s.motion (fun _ e => v _ (tk.first e)) low)
    exact fun T t h => g T (fun _ w => (t w).1) h
  | plane =>
    intro T sub con
    have h (i) (mi : i ∈ T) := (sub mi).1
    have g := c T (fun _ u => (sub u).1) con 0 (.inl rfl) (fun _ z => signed_plane (sub z).2)
    have d := g.safe (P := P) (fun _ z => v _ (tk.first (h _ z).1)) low
    exact d.imp (fun a _ b => tk.safe (y _ (h _ b).1) (a _ b))
      (fun a _ b => tk.safe (y _ (h _ b).1) (a _ b))

theorem RankSpace.limit (v : RankSpace J K p I P Q)
    (mi : i ∈ P) (m : (i,j) ∈ closure (ordinaryErrors J K p P Q)) : Bond J K p j i := by
  obtain ⟨tk,f,w⟩ := v
  have mj := (ordinary_closure m).2
  have eq : j ≠ i := fun y => w _ mi (y ▸ mj)
  have ii := tk.first mi
  have jj := closure_minimal tk.last tk.comp.isClosed mj
  obtain ⟨u,z,r⟩ := exists_seq_forall_of_frequently
    ((mem_closure_iff_frequently.mp m).mono fun _ e => e.2.2.1)
  obtain ⟨_,zi,fi⟩ := (f _ ii).near tendsto_const_nhds z.fst_nhds
  obtain ⟨_,zj,fj⟩ := (f _ jj).near tendsto_const_nhds z.snd_nhds
  have same := tendsto_nhds_unique (fj.congr (fun n => (r n).same)) fi
  have le := le_of_tendsto_of_tendsto zj zi (Eventually.of_forall fun n => (r n).lt.le)
  exact ⟨f _ jj,f _ ii,same,le.lt_of_ne (fun y => eq (tk.inj jj ii (Prod.ext y same)))⟩

theorem HighChoices.avoid (c : HighChoices J K p .plane P Q)
    (v : RankSpace J K p I P Q) (w : LowerBy (Chord.image J K p) f I)
    (mi : i ∈ marked J K p .plane P Q) :
    f i ∉ envelope f (ordinaryErrors J K p P Q) := by
  obtain ⟨tk,live,d⟩ := v
  have p0 := mi.1.1
  have y := signed_plane mi.2
  apply (tk.lower w).avoid ordinary_sub (tk.first p0)
    ((congrArg Prod.snd (w.fixed (tk.first p0))).trans y)
  · intro j z
    have r := RankSpace.limit ⟨tk,live,d⟩ p0 z
    have a := c {i} (singleton_subset_iff.mpr mi.1) isPreconnected_singleton 0 (.inl rfl)
      (by simpa using y)
    have n : ¬ Full (level J K p 0) j i := by
      intro u
      exact a.elim (fun b => b _ rfl _ (ordinary_closure z).2 r u.1)
        (fun b => b _ rfl _ (ordinary_closure z).2 r u.2)
    rw [← y] at n
    obtain ⟨x,e,b⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
      (pin_level r.high r.low n)).exists
    exact e.2.2.2 ((b e.2.2.1).trans y)
  exact fun _ e => d i p0 (ordinary_closure e).2

theorem HighChoices.clear (c : HighChoices J K p m P Q)
    (v : RankSpace J K p I P Q) (w : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (fr : FreeSigned J K p m f P Q F) :
    ClearsSigned J K p m f I P Q F := by
  classical
  intro δ pos
  let E := if m = .plane then envelope f (ordinaryErrors J K p P Q) else ∅
  have ce : IsClosed E := by
    unfold E
    split
    · exact envelope_closed _ _
    exact isClosed_empty
  have tk := v.1
  have out (i) (a : i ∈ marked J K p m P Q) :
      i ∉ closure Q ∧ f i ∉ F ∪ stillSet δ m ∪ E := by
    obtain ⟨⟨mi,j,mj,t,e⟩,sg⟩ := a
    have b : Bond J K p j i := ⟨v.2.1 _ (tk.last mj),v.2.1 _ (tk.first mi),e.symm,t⟩
    refine ⟨v.2.2 _ mi,not_or.mpr ⟨not_or.mpr ⟨(fr i mi j mj b sg).1,
      still_off w (tk.first mi) pos sg⟩,?_⟩⟩
    unfold E
    split
    case isTrue e =>
      subst m
      exact c.avoid v w ⟨⟨mi,j,mj,t,e⟩,sg⟩
    exact notMem_empty _
  obtain ⟨H,g⟩ := tk.submotion (S := marked J K p m P Q) w ((cf.union (still_closed _ _)).union ce) pos
    (fun _ a => tk.first a.1.1) out (c.groups v)
  have u : Cleared H f I P Q {y | Signed m y} F δ := by
    apply Partial.finish (S := marked J K p m P Q)
      {g with fixed := g.fixed.mono (subset_union_left.trans subset_union_left)}
    intro i mi j mj t e y
    have b := Bond.of_lower w (tk.first mi) (tk.last mj) (v.2.1 _ (tk.first mi))
      (v.2.1 _ (tk.last mj)) t e
    rw [w.fixed (tk.first mi)] at y
    exact ⟨⟨mi,j,mj,b.lt,b.same.symm⟩,y⟩
  refine ⟨H,u,?_,still_yields w (g.fixed.mono (subset_union_right.trans subset_union_left))⟩
  intro i mi j mj b n
  have z : ordinate J K p i ≠ 0 := fun e => n (.inl e)
  have plane : m = .plane := by cases m <;> first | rfl | exact (n (.inr rfl)).elim
  have m0 : (i,j) ∈ closure (ordinaryErrors J K p P Q) := subset_closure ⟨mi,mj,b,z⟩
  have fixed (x) (t : x ∈ traceOf f (ordinaryErrors J K p P Q)) (nz : x.2.2 ≠ 0) :
      (H : Strip → Strip) =ᶠ[𝓝 x] id := by
    filter_upwards [envelope_mem t nz] with y my
    exact g.fixed (.inr (by unfold E; rwa [ite_eq_left plane]))
  exact ⟨fixed _ (.inl ⟨(i,j),m0,rfl⟩) (by rw [w.fixed (tk.first mi)]; exact z),
    fixed _ (.inr ⟨(i,j),m0,rfl⟩) (by rw [w.fixed (tk.last mj)]; exact b.on.trans_ne z)⟩

end
end Tame.Level
end

/-! ## Intrexagon.TwinFlat -/
section

/-!
# Uniform signs and the flat lower ends at two highest cuts
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j u q L l r R h : ℝ} {s : Bool} {m : Mode}

theorem UniformSide.restrict (h : UniformSide J K p s (Icc L R)) (la : L ≤ a) (br : b ≤ R) :
    UniformSide J K p s (Ico a b) :=
  fun _ mi => h _ ⟨la.trans mi.1,mi.2.le.trans br⟩

theorem ClearArc.one_sign (w : ClearArc J K p L t R)
    (share : ∀ i ∈ Icc L R, Shares (signal J K p) t i)
    (miss : t ∉ bothSet (signal J K p)) : ∃ s, UniformSide J K p s (Icc L R) := by
  by_cases n : Minus (signal J K p) t
  · refine ⟨false,fun _ mi a => miss ⟨w.v.zero,(share _ mi).1 ?_,n⟩⟩
    simpa [level_zero,orients] using a
  exact ⟨true,fun _ mi a => n ((share _ mi).2 (by simpa [level_zero,orients] using a))⟩

theorem ClearArc.left_flat (w : ClearArc J K p L t R)
    (v : Survey J K p t m) (lt : l < t) (rr : r < R)
    (share : ∀ i ∈ Icc L R, Shares (signal J K p) t i)
    (before : (∃ d ∈ Ico t r, StraddleB J K p m l d) ∨
      ∀ j ∈ Ico L t, Flat (signal J K p) j)
    (noF : ∀ j ∈ Icc L l, ∀ i ∈ Ioo t r, ¬ StraddleF J K p m j i)
    (side : UniformSide J K p s (Icc L R)) (mj : j ∈ Ico L l) (mi : i ∈ Ioo l r)
    (b : Bond J K p j i) (y : ordinate J K p i = 0) :
    Flat (level J K p 0) j := by
  have jt := mj.2.trans lt
  rcases lt_trichotomy i t with it|rfl|ti
  · rcases before with ⟨d,md,u⟩|z
    · have B : BPair J K p m l d := ⟨lt.trans_le md.1,u⟩
      have dr := (md.2.trans rr).le
      exact B.uniform_flat w.toTarget v mj ⟨mi.1,it.trans_le md.1⟩ dr
        (side.restrict mj.1 dr) b y
    rw [level_zero]
    exact z j ⟨mj.1,jt⟩
  · rw [level_zero]
    by_contra n
    exact w.left j ⟨mj.1,jt⟩
      ⟨⟨_,by rw [← on_alt w.v.mark]; exact b.lt,w.v.mate b.low b.same⟩,
        (share _ ⟨mj.1,(jt.trans w.tr).le⟩).full n⟩
  refine uniform_final (side.restrict mj.1 (mi.2.trans rr).le) ?_
    (noF _ (Ico_subset_Icc_self mj) _ ⟨ti,mi.2⟩) b y
  rw [level_zero]
  exact gap_at (w.v.not_flat w.fail) jt ti

theorem Twins.left_flat (w : Twins J K p m L l t r R)
    (side : UniformSide J K p s (Icc L R)) (mj : j ∈ Ico L l) (mi : i ∈ Ioo l r)
    (b : Bond J K p j i) (y : ordinate J K p i = 0) :
    Flat (level J K p 0) j := by
  exact w.st.toClearArc.left_flat w.sur w.lt w.rr w.st.share
    (w.left.guard.imp (fun z => ⟨t,⟨le_rfl,w.tr⟩,.inl z⟩) w.st.flat_left)
    (fun _ mu _ mv => w.noF _ ⟨mu.1,mu.2.trans_lt w.lt⟩ _ ⟨mv.1,(mv.2.trans w.rr).le⟩)
    side mj mi b y

theorem Twins.flat (w : Twins J K p m L l t r R)
    (side : UniformSide J K p s (Icc L R)) :
    FlatErrors J K p (Ioo l r) (wings L l r R) := by
  intro j mj i mi b y
  rcases mj with h|h
  · exact w.left_flat side h mi b y
  exact unturn_flat (w.back.left_flat side.turn ⟨sub_le_sub_left h.2 _,sub_lt_sub_left h.1 _⟩
    ⟨sub_lt_sub_left mi.2 _,sub_lt_sub_left mi.1 _⟩ b.back ((back_ordinate _ _ _ _).trans y))

end
end Tame.Level
end

/-! ## Intrexagon.TwinOrder -/
section

/-!
# The two highest returns admit an inward motion
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a c i j u k x L l r R h : ℝ} {s : Bool} {m : Mode}
  {T P Q : Set ℝ}
variable {f : ℝ → Strip} {F : Set Strip}

theorem PairFrame.ranks (h : PairFrame (Chord.image J K p) L l r R)
    (fronts : ∀ i ∈ Icc L R, front J K p i) (sub : P ⊆ Ioo l r) (out : Q ⊆ wings L l r R) :
    RankSpace J K p (Icc L R) P Q := by
  refine ⟨{h.pieces with first := sub.trans h.pieces.first, last := out.trans h.pieces.last},
    fronts,?_⟩
  intro i mi ci
  exact (closed_wings (closure_mono out ci)).elim
    (fun z => (sub mi).1.not_ge z.2) (fun z => (sub mi).2.not_ge z.1)

theorem PairFrame.signed (h : PairFrame (Chord.image J K p) L l r R)
    (fronts : ∀ i ∈ Icc L R, front J K p i)
    (c : HighChoices J K p m (Ioo l r) (wings L l r R)) :
    SignedMiddle J K p m L l r R :=
  c.clear (h.ranks fronts Subset.rfl Subset.rfl) (no_lower _ _)
    isClosed_empty (fun _ _ _ _ _ _ => ⟨notMem_empty _,notMem_empty _⟩)

theorem PairFrame.aligned (h : PairFrame (Chord.image J K p) L l r R)
    (fronts : ∀ i ∈ Icc L R, front J K p i)
    (side : UniformSide J K p s (Icc L R))
    (flat : FlatErrors J K p (Ioo l r) (wings L l r R))
    (off : m = .straight → HighChoices J K p .straight (trimmed J K p (Ioo l r))
      (trimmed J K p (wings L l r R))) :
    SignedMiddle J K p m L l r R := by
  have a := Aligned.plain (no_lower _ _) fronts (fun _ u => uniform_ordinate (side _ u) (fronts _ u))
  refine a.clear h.pieces (fun _ _ sub z => (h.thin z).mono sub) ?_ flat ?_
    isClosed_empty (fun _ _ _ _ _ => ⟨notMem_empty _,fun _ => notMem_empty _⟩)
  · intro e f u F cf _ out
    exact (off e).clear (h.ranks fronts (fun _ x => x.1) (fun _ x => x.1)) u cf out
  intro j mj cj
  have z := closure_minimal Ioo_subset_Icc_self isClosed_Icc cj
  exact mj.elim (fun u => u.2.not_ge z.1) (fun u => u.1.not_ge z.2)

theorem Twins.signed (w : Twins J K p m L l t r R) (sp : Split J K p) :
    SignedMiddle J K p m L l r R := by
  have h := w.st.pair w.sur sp w.ll (w.lt.trans w.tr) w.rr
  by_cases one : t ∈ bothSet (signal J K p)
  · exact h.signed w.st.live (fun _ e c _ s => w.choose Subset.rfl Subset.rfl s (fun _ => one) e c)
  obtain ⟨s,side⟩ := w.st.toClearArc.one_sign w.st.share one
  apply h.aligned w.st.live side (w.flat side)
  rintro rfl T err con k sg y
  rcases T.eq_empty_or_nonempty with rfl|⟨i,u⟩
  · simp [chosenSign]
  exact w.choose (P := trimmed J K p (Ioo l r)) (Q := trimmed J K p (wings L l r R))
    (fun _ z => z.1) (fun _ z => z.1) sg
    (fun e => ((err u).1.2 ((y _ u).trans e)).elim) err con y

theorem Twins.inward (w : Twins J K p m L l t r R) (sp : Split J K p) (dust : Dust J K p m) :
    Inward J K p L l t r R :=
  (w.signed sp).finish (upper_twins w.st.toTarget w.sur w.noF w.noB w.ll.le w.lt w.tr w.rr.le
    w.left w.right) w.st.toTarget w.sur sp dust w.ll w.lt w.tr w.rr
    (FinishMiddle.on_line (w.left.on w.st.v) (by simpa only [back_ordinate] using w.right.on w.st.v.back))

end
end Tame.Level
end

/-! ## Intrexagon.AfterTwins -/
section

/-!
# Three remaining comparisons after eliminating the two highest returns
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

structure MoveData (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  sur : Survey J K p t m
  sp : Split J K p
  dust : Dust J K p m

def CoverMove : Prop :=
  ∀ {J K p t m L l r R}, MoveData J K p t m → ClearArc J K p L t R → L < l → r < R →
    Covered J K p m L l t r R → Inward J K p L l t r R

def ShortMove : Prop :=
  ∀ {J K p t m L l r R a d}, MoveData J K p t m → Secluded J K p L t R → L < l → r < R →
    Short J K p m L a l t d r R → (proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l)) →
    Inward J K p L l t r R

def UpperMove : Prop :=
  ∀ {J K p t m L l r R a}, MoveData J K p t m → Stable J K p L t R → L < l → l < t → r < R →
    UpperShort J K p m L a l t r R → Inward J K p L l t r R

structure ThreeCases : Prop where
  cover : CoverMove
  short : ShortMove
  upper : UpperMove

theorem ThreeCases.two (h : ThreeCases) : TwoCutMoves := by
  intro J K p t m v _ sp dust
  have data : MoveData J K p t m := ⟨v,sp,dust⟩
  refine ⟨fun {_ _ _ _} => h.cover data,fun {_ _ _ _ _ _} => h.short data,
    fun {_ _ _ _ _} => h.upper data,?_⟩
  intro L l r R w f b ll lt tr rr x y
  exact Twins.inward ⟨w,v,f,b,ll,lt,tr,rr,x,y⟩ sp dust

end
end Tame.Level
end

/-! ## Intrexagon.CoverFence -/
section

/-!
# Convex exclusion against both exterior intervals of a covered middle
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {P Q : Set ℝ}

def CoveredSide (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ x y, x < y → Icc x y ⊆ P → ∀ j ∈ Q,
    (∀ i ∈ Icc x y, alt J K p j < alt J K p i) →
    proj J K p j ∉ interior (body J K p x y)

theorem Target.protect_right (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (la : L ≤ a) (al : a ≤ l) (lr : l < r) (rr : r ≤ R)
    (q : StraddleF J K p .plane a r) (n : ordinate J K p r ≠ 0) :
    CoveredSide J K p (Icc l r) (Ioc r R) := by
  intro x y xy sub j mj above
  have h := sub (left_mem_Icc.mpr xy.le)
  have k := sub (right_mem_Icc.mpr xy.le)
  have sep : SeparateLevels J K p .plane r j :=
    fun y => (n (y.1.resolve_right (by intro e; cases e))).elim
  have inc := Icc_subset_Icc (la.trans al) rr
  exact (q.bond.exclusion (q.ordinary n) s.lines s.absent (al.trans h.1) xy k.2 mj.1
    (mj.2.trans_lt w.rp) (w.pl.trans_le (add_le_add_left la _))
    (fun _ m => w.live _ (inc (sub m))) (w.live _ ⟨la.trans (al.trans (lr.trans mj.1).le),mj.2⟩)
      above sep).self_of_nhds

theorem Target.protect_left (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (ll : L ≤ l) (lr : l < r) (rd : r ≤ d) (dr : d ≤ R)
    (q : StraddleB J K p .plane l d) (n : ordinate J K p l ≠ 0) :
    CoveredSide J K p (Icc l r) (Ico L l) := by
  have z := w.back.protect_right s.back (sub_le_sub_left dr _) (sub_le_sub_left rd _)
    (sub_lt_sub_left lr _) (sub_le_sub_left ll _) q.back ((back_ordinate _ _ _ _).trans_ne n)
  intro x y xy sub j mj above
  rw [← back_body,← proj_backwards]
  apply z _ _ (sub_lt_sub_left xy _) _ _ ⟨sub_lt_sub_left mj.2 _,sub_le_sub_left mj.1 _⟩
  · intro i hi
    have y := above (backwards i) (by rw [← back_icc]; exact mem_image_of_mem _ hi)
    change alt J K.back (-p) (backwards j) < alt J K.back (-p) i
    rw [← back_back i,alt,alt,back_ray,back_ray]
    exact y
  intro i hi
  have h := sub (reverse_icc hi)
  change i ∈ Icc (backwards r) (backwards l)
  simpa only [back_back] using (show backwards (backwards i) ∈ Icc (backwards r) (backwards l) from
    ⟨sub_le_sub_left h.2 _,sub_le_sub_left h.1 _⟩)

theorem Covered.protect (q : Covered J K p .plane L l t r R)
    (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (x : ordinate J K p l ≠ 0) (y : ordinate J K p r ≠ 0) :
    CoveredSide J K p (Ioo l r) (wings L l r R) := by
  obtain ⟨a,d,g,rd⟩ := q
  have lr := g.lt.trans g.tr
  have b := w.protect_left s (g.start.trans g.al) lr rd g.dr g.b x
  have e := w.protect_right s g.start g.al lr g.endR g.f y
  intro h k hk sub j mj
  exact mj.elim (b _ _ hk (sub.trans Ioo_subset_Icc_self) _)
    (e _ _ hk (sub.trans Ioo_subset_Icc_self) _)

end
end Tame.Level
end

/-! ## Intrexagon.CoverRoom -/
section

/-!
# A uniform window around each conflicting visit
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {u v : Z}

/-- The marks which still meet a particular fiber have their old germs.
No converse is needed for marks already displaced from the fiber. -/
def AtFiber (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (I : Set ℝ) (u : Z) :=
  ∀ i ∈ visits f I u, f =ᶠ[𝓝[I] i] Chord.image J K p

theorem OriginalOver.fiber (o : OriginalOver J K p f I u) : AtFiber J K p f I u :=
  fun i m => o i m.1 (.inl m.2)

theorem AtFiber.here (o : AtFiber J K p f I u) (m : i ∈ visits f I u) :
    f i = Chord.image J K p i := (o _ m).self_of_nhdsWithin m.1

theorem AtFiber.near (o : AtFiber J K p f I u) (c : ContinuousOn f I)
    (k : IsCompact I) :
    ∀ᶠ v in 𝓝 u, ∀ j ∈ I, (f j).2 = v → f j = Chord.image J K p j := by
  obtain ⟨ρ,pos,y⟩ := Tip.localize (p := fun j => f j = Chord.image J K p j) k c.snd
    (fun i mi e => o i ⟨mi,e⟩)
  filter_upwards [ball_mem_nhds u pos] with v m j mj e
  exact y j mj (by rw [e]; exact m)

theorem free_window (h : Pieces f I P Q) (mi : i ∈ P) (n : i ∉ closure Q) :
    ∃ ρ > 0, ∀ j ∈ Q, dist (f j).2 (f i).2 < ρ → (f j).1 ≤ (f i).1 + ρ →
      (f j).1 < (f i).1 - ρ := by
  have inc := closure_minimal h.last h.comp.isClosed
  have k := (h.comp.of_isClosed_subset isClosed_closure inc).image_of_continuousOn (h.cont.mono inc)
  have out : f i ∉ f '' closure Q := by
    rintro ⟨j,v,e⟩
    exact n ((h.inj (inc v) (h.first mi) e) ▸ v)
  obtain ⟨ρ,pos,r⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.isClosed.isOpen_compl.mem_nhds out)
  refine ⟨ρ,pos,?_⟩
  intro j mj d a
  by_contra! b
  have q : f j ∈ closedBall (f i) ρ := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,d.le⟩
  exact r q (mem_image_of_mem _ (subset_closure mj))

variable {L l r R w : ℝ}

theorem CoveredSide.protect (pr : CoveredSide J K p P Q)
    (h : MiddleData J K p L l t r R f) (o : AtFiber J K p f (Icc L R) u)
    (xy : x < y) (sub : Icc x y ⊆ P)
    (low : ∀ᶠ v in 𝓝 u, ∀ j ∈ wings L l r R, (f j).1 ≤ a → (f j).2 = v → j ∈ Q)
    (higher : ∀ᶠ v in 𝓝 u, ∀ j ∈ wings L l r R, (f j).1 ≤ a → (f j).2 = v →
      ∀ i ∈ Icc x y, (f j).1 < alt J K p i) :
    Shield f (wings L l r R) u a (body J K p x y) := by
  filter_upwards [low,higher,o.near h.frame.cont isCompact_Icc] with v safe cond orig j mj l0 e
  have s := orig j (h.frame.pieces.last mj) e
  have p0 : proj J K p j = v := (congrArg Prod.snd s).symm.trans e
  rw [← p0]
  exact pr x y xy sub j (safe j mj l0 e)
    (fun i k => (congrArg Prod.fst s).symm.trans_lt (cond j mj l0 e _ k))

/-- A local guard and a guard on the whole middle interval need the same hull.
Only the visits below the specified level need protection. -/
theorem CoveredSide.hull (pr : CoveredSide J K p P Q)
    (h : MiddleData J K p L l t r R f) (o : AtFiber J K p f (Icc L R) u)
    (mi : i ∈ Ioo l r) (e : (f i).2 = u) (cc : OrdinaryContact J K p f (Icc L R) i j)
    (ib : i ≠ b) (win : P ∈ 𝓝 i)
    (low : ∀ᶠ v in 𝓝 u, ∀ j ∈ wings L l r R, (f j).1 ≤ w → (f j).2 = v → j ∈ Q) :
    ∃ H a, Convex ℝ H ∧ (interior H).Nonempty ∧ u ∈ H ∧ (f i).1 < a ∧
      Shield f (wings L l r R) u (min a w) H ∧
      ∀ᶠ j in 𝓝[Icc L R] i, j ∈ Ioo l r ∧ (f j).2 ∈ H ∧
        H ⊆ nearbyHull (proj J K p) (Ioo l r) b j := by
  have tk := h.frame.pieces
  have n : i ∉ closure (wings L l r R) := fun ci =>
    (closed_wings ci).elim (fun z => mi.1.not_ge z.2) (fun z => mi.2.not_ge z.1)
  obtain ⟨η,pos,avoid⟩ := free_window tk mi n
  have ai : (f i).1 = alt J K p i := congrArg Prod.fst (o.here ⟨tk.first mi,e⟩)
  have ht : ∀ᶠ s in 𝓝 i, (f i).1 - η < alt J K p s :=
    (alt_ct cc.aligned.high).eventually (lt_mem_nhds ((sub_lt_self _ pos).trans_eq ai))
  obtain ⟨x,y,xy,inc,big,touch,ne⟩ := cc.hull tk h.target (Subset.refl _) h.dust h.survey.lines ib
    (inter_mem ht (inter_mem win (isOpen_Ioo.mem_nhds mi))) (fun _ v => v.2.2)
  refine ⟨body J K p x y,(f i).1+η,convex_convexHull ℝ _,big,e ▸ touch,
    lt_add_of_pos_right _ pos,?_,ne⟩
  apply pr.protect h o xy (fun _ v => (inc v).2.1)
  · exact low.mono fun _ ok j mj l0 => ok j mj (l0.trans (min_le_right _ _))
  filter_upwards [ball_mem_nhds u pos] with v m j mj l0 eq i' k'
  have lt := avoid j mj (by rw [eq,e]; exact m) (l0.trans (min_le_left _ _))
  exact lt.trans (inc k').1

end
end Tame.Level
end

/-! ## Intrexagon.CoverZone -/
section

/-!
# Protected displacements of all errors over one of the cut projections
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f : ℝ → Strip} {P Q : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
  {H : Set Z}

def overErrors (f : ℝ → Strip) (P Q : Set ℝ) (u : Z) :=
  {i ∈ conflicts f P Q | (f i).2 = u}

theorem MiddleData.zone (h : MiddleData J K p L l t r R f)
    (pr : CoveredSide J K p (Ioo l r) (wings L l r R)) (o : OriginalOver J K p f (Icc L R) u)
    (m : i ∈ overErrors f (Ioo l r) (wings L l r R) u) (low : z < (f i).1) :
    ∃ V ∈ 𝓝[Icc L R] i, ∃ H a,
      PushZone f (Ioo l r) (wings L l r R) z u (fun _ => univ) V H a := by
  obtain ⟨⟨mi,j,mj,lt,e⟩,y⟩ := m
  obtain ⟨H,a,c,v,atb,ap,s,ne⟩ := pr.hull (w := (f i).1 + 1) h o.fiber mi y
    (h.traces _ mi _ mj lt e) mi.1.ne' (isOpen_Ioo.mem_nhds mi)
    (Eventually.of_forall fun _ _ m _ _ => m)
  apply s.push h.frame.pieces mi mj (e.symm.trans y) lt low
    (lt_min ap (lt_add_of_pos_right _ one_pos)) c v atb
  exact ne.mono fun _ w => ⟨w.1,w.2.1,subset_univ _⟩

def MiddlePush (f : ℝ → Strip) (L l r R : ℝ) (u : Z) (z : ℝ)
    (F : Set Strip) (M : Strip ≃ₜ Strip) :=
  Pushed f (Icc L R) (Ioo l r) (wings L l r R) z F u
    (ErrorFootprint f (Ioo l r) (wings L l r R)) (fun _ => univ)
    (overErrors f (Ioo l r) (wings L l r R) u) M

theorem MiddleData.push (h : MiddleData J K p L l t r R f)
    (pr : CoveredSide J K p (Ioo l r) (wings L l r R)) (o : OriginalOver J K p f (Icc L R) u)
    (cf : IsClosed F) (free : Tame.Clear.Free f (Icc L R) F u) (pos : 0 < δ) :
    ∃ z M, Stack.Small M δ ∧ MiddlePush f L l r R u z F M := by
  have a := h.frame
  obtain ⟨i,_,b⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr a.whole.le) a.cont.fst
  refine ⟨(f i).1-1,?_⟩
  apply push_targets (B := overErrors f (Ioo l r) (wings L l r R) u) a.cont isCompact_Icc a.inj (a.thin u) cf free h.weak.small
    (fun j e => ⟨a.pieces.first e.1.1,e.2⟩) _ pos
  exact fun j m => h.zone pr o m ((sub_lt_self _ one_pos).trans_le (b (a.pieces.first m.1.1)))

end
end Tame.Level
end

/-! ## Intrexagon.CoverTrace -/
section

/-!
# Surviving errors have their original germs after a protected push
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z}

theorem MiddlePush.outer (w : MiddlePush f L l r R u z F M)
    (hi : i ∈ Icc L R) (n : i ∉ Ioo l r) : M (f i) = f i := by
  by_contra e
  exact n (w.change i hi e).piece

theorem MiddlePush.wing (w : MiddlePush f L l r R u z F M)
    (m : j ∈ wings L l r R) : Still f (Icc L R) M j := by
  have e : j ∈ (Icc l r)ᶜ := fun t =>
    m.elim (fun v => v.2.not_ge t.1) (fun v => v.1.not_ge t.2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isClosed_Icc.isOpen_compl.mem_nhds e)] with x hx y
  exact w.outer hx (fun a => y (Ioo_subset_Icc_self a))

theorem MiddlePush.stays (w : MiddlePush f L l r R u z F M)
    (h : PairFrame f L l r R) (mi : i ∈ Ioo l r) (mj : j ∈ wings L l r R)
    (lt : (M (f j)).1 < (M (f i)).1) (e : (M (f i)).2 = (M (f j)).2) :
    (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧ (f i).2 ≠ u ∧ Still f (Icc L R) M i := by
  rw [w.height,w.height] at lt
  rw [(w.wing mj).at_point (h.pieces.last mj)] at e
  have k := h.pieces.first mi
  have ei : M (f i) = f i := by
    by_contra n
    exact (w.change i k n).clear _ mj lt e
  rw [ei] at e
  have b : i ∈ conflicts f (Ioo l r) (wings L l r R) := ⟨mi,j,mj,lt,e⟩
  have away : (f i).2 ≠ u := fun y => w.moves i ⟨b,y⟩ (by rw [ei,y])
  exact ⟨lt,e,away,w.quiet i k ⟨i,b,rfl⟩ away ei j mj lt e⟩

theorem MiddlePush.next (w : MiddlePush f L l r R u z F M)
    (h : MiddleData J K p L l t r R f) : MiddleData J K p L l t r R (M ∘ f) := by
  refine ⟨h.target,h.survey,h.dust,h.frame.moved (w.thin ordConnected_Icc h.frame.thin),?_⟩
  intro i mi j mj lt e
  obtain ⟨a,b,_,c⟩ := w.stays h.frame mi mj lt e
  have v := h.traces i mi j mj a b
  exact ⟨v.aligned,v.off,v.weak,v.high.still c,v.low.still (w.wing mj)⟩

theorem MiddlePush.shrinks (w : MiddlePush f L l r R u z F M)
    (h : PairFrame f L l r R) :
    ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R) ⊆
      ErrorFootprint f (Ioo l r) (wings L l r R) \ {u} := by
  rintro _ ⟨i,⟨mi,j,mj,lt,e⟩,rfl⟩
  obtain ⟨a,b,n,c⟩ := w.stays h mi mj lt e
  simp only [Function.comp_apply,c.at_point (h.pieces.first mi)]
  exact ⟨⟨i,⟨mi,j,mj,a,b⟩,rfl⟩,n⟩

end
end Tame.Level
end

/-! ## Intrexagon.CoverBoth -/
section

/-!
# The two ordinary cut projections, including a common projection
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

theorem MiddlePush.ends (w : MiddlePush f L l r R u z F M)
    (h : PairFrame f L l r R) (e : i ∈ ({l,r} : Set ℝ)) : (M ∘ f) i = f i := by
  apply w.outer
  · apply h.middle
    rcases e with g|g
    · rw [g]
      exact left_mem_Icc.mpr h.gap.le
    rw [mem_singleton_iff.mp g]
    exact right_mem_Icc.mpr h.gap.le
  exact fun a => e.elim (fun b => a.1.ne b.symm) (fun b => a.2.ne (mem_singleton_iff.mp b))

theorem OriginalOver.keep (o : OriginalOver J K p f I v) (c : ContinuousOn f I)
    (fixed : ∀ᶠ w in 𝓝 v, ∀ x : Strip, x.2 = w → M x = x) :
    OriginalOver J K p (M ∘ f) I v := by
  intro i m h
  have k : (f i).2 = v ∨ proj J K p i = v := by
    apply h.imp_left
    change (M (f i)).2 = v → _
    intro e
    have a := M.injective (fixed.self_of_nhds _ e)
    exact (congrArg Prod.snd a).symm.trans e
  have b := o i m k
  have g : (f i).2 = v := k.elim id (fun y =>
    (congrArg Prod.snd (b.self_of_nhdsWithin m)).trans y)
  rw [← g] at fixed
  filter_upwards [(c.snd i m).eventually fixed,b] with j u p using (u _ rfl).trans p

theorem two_windows (f : ℝ → Strip) (I : Set ℝ) (u v : Z) :
    ∃ F, IsClosed F ∧ Tame.Clear.Free f I F u ∧
      (v ≠ u → ∀ᶠ w in 𝓝 v, ∀ x : Strip, x.2 = w → x ∈ F) := by
  by_cases e : v = u
  · exact ⟨∅,isClosed_empty,fun _ _ h => h.elim,fun n => (n e).elim⟩
  obtain ⟨ρ,pos,lt⟩ := exists_between (dist_pos.mpr (Ne.symm e))
  refine ⟨Prod.snd ⁻¹' closedBall v ρ, isClosed_closedBall.preimage continuous_snd,?_,?_⟩
  · intro i hi
    simp only [mem_preimage,hi.2,mem_closedBall,not_le]
    exact lt
  intro _
  filter_upwards [closedBall_mem_nhds v pos] with w y x a
  exact (show x.2 ∈ closedBall v ρ by rw [a]; exact y)

theorem MiddleData.both (h : MiddleData J K p L l t r R f)
    (pr : CoveredSide J K p (Ioo l r) (wings L l r R))
    (ol : OriginalOver J K p f (Icc L R) (f l).2)
    (or' : OriginalOver J K p f (Icc L R) (f r).2) : OpenLow f L l r R := by
  obtain ⟨F,cf,e,s⟩ := two_windows f (Icc L R) (f l).2 (f r).2
  apply OpenLow.seq
  intro δ pos
  obtain ⟨z,M,sm,w⟩ := h.push pr ol cf e pos
  have g := w.next h
  have left := w.ends h.frame (i := l) (Or.inl rfl)
  have right := w.ends h.frame (i := r) (Or.inr rfl)
  have y : (f l).2 ∉ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R) :=
    fun t => (w.shrinks h.frame t).2 rfl
  refine ⟨M,w.approx,sm,?_⟩
  by_cases eq : (f r).2 = (f l).2
  · apply g.frame.clear g.weak
    · rwa [left]
    rwa [right,eq]
  have o : OriginalOver J K p (M ∘ f) (Icc L R) (f r).2 :=
    or'.keep h.frame.cont (by
      filter_upwards [s eq] with x m a b using w.fixed (m a b))
  apply OpenLow.seq
  intro ε pe
  obtain ⟨b,N,sn,d⟩ := g.push pr o isClosed_empty (fun _ _ a => a.elim) pe
  have k := d.next g
  refine ⟨N,d.approx,sn,k.frame.clear k.weak ?_ ?_⟩
  · rw [d.ends g.frame (Or.inl rfl),left]
    exact fun a => y (d.shrinks g.frame a).1
  rw [d.ends g.frame (Or.inr rfl),right]
  exact fun a => (d.shrinks g.frame a).2 rfl

theorem Covered.ordinary (q : Covered J K p .plane L l t r R)
    (x : ordinate J K p l ≠ 0) (y : ordinate J K p r ≠ 0) :
    FinishMiddle J K p .plane L l t r R := by
  intro _ f h
  apply h.both (q.protect h.target h.survey x y)
  · rw [h.cuts l (.inl rfl)]
    exact h.read l (.inl rfl) x
  rw [h.cuts r (.inr rfl)]
  exact h.read r (.inr rfl) y

end
end Tame.Level
end

/-! ## Intrexagon.JointSweep -/
section

/-!
# One displacement for both ranks
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {a b d i j x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {B : ℝ → Set Event} {A : Bool → Set Strip} {s : Bool}

def bothTests (f : ℝ → Strip) (P Q : Set ℝ) : Set Flow.Times :=
  tests f P Q ∪ reversedTests f P Q

theorem pairedReview (tk : Pieces f I P Q) : Review f I (bothTests f P Q) := by
  refine ⟨tk.comp,tk.cont,tk.inj,union_subset tk.review.inside tk.reversed.inside,?_⟩
  rintro w (h|h)
  · exact tk.review.sameX _ h
  exact tk.reversed.sameX _ h

theorem bothFlip {i j : ℝ} (h : (i,j) ∈ bothTests f P Q) : (j,i) ∈ bothTests f P Q :=
  h.elim Or.inr Or.inl

def Obstacle (A : Bool → Set Strip) (B : ℝ → Set Event) (s : Bool) (z : Strip) :=
  blocked (A s) (B (weight s)) z

/-- Each endpoint may be stationary, but one must be free to move. -/
def Drives (A : Bool → Set Strip) (B : ℝ → Set Event) (u v : Strip) :=
  ∃ s : Bool, u ∈ A (!s) ∧ v ∈ A s ∧
    ¬ (Obstacle A B s u ∧ Obstacle A B (!s) v)

structure JointSweep (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (P Q : Set ℝ)
    (A : Bool → Set Strip) (δ : ℝ) : Prop where
  appr : PL.Made M
  short : Stack.Small M δ
  fixed : ∀ x, x ∈ A true → x ∈ A false → M x = x
  toward : ∀ s : Bool, ∀ x ∈ A (!s), 0 ≤ weight s * ((M x).2.2 - x.2.2)
  height : ∀ x, (M x).1 = x.1
  horiz : ∀ x, (M x).2.1 = x.2.1
  thin : ∀ L R, (∀ u, Thin f (Icc L R) u) → ∀ u, Thin (M ∘ f) (Icc L R) u
  old : ∀ i j, (i,j) ∈ bothTests f P Q → (M (f i)).2 = (M (f j)).2 →
    (f i).2.2 = (f j).2.2 ∧ ¬ Drives A (events f (bothTests f P Q)) (f i) (f j)

theorem jointSweep (pos : 0 < δ) (f : ℝ → Strip) (P Q : Set ℝ) (A : Bool → Set Strip) :
    ∃ M, JointSweep M f P Q A δ := by
  let G := Homeomorph.refl Strip
  have g : PL.Made G := (PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made
  let B := events f (bothTests f P Q)
  let z := stepY G δ (A true) (A false) (B 1) (B (-1))
  obtain ⟨a,m,th⟩ := choose_scale z f
  obtain ⟨M,ap,sm,e⟩ := scaled_slide g pos (A true) (A false) (B 1) (B (-1)) m
  have eq (x : Strip) : M x = scaled z a x := e x
  have strict (i j : ℝ) (h : (i,j) ∈ bothTests f P Q) (l : (f i).2.2 < (f j).2.2) :
      (M (f i)).2.2 < (M (f j)).2.2 := by
    rw [eq,eq]
    exact scaled_gap (E := B 1) (F := B (-1)) (A := A true) (B := A false) m l
      (.inr (rising_event h l)) (.inr (falling_event (bothFlip h) l)) G δ
  refine ⟨M,ap,sm,?_,?_,fun x => by rw [eq]; rfl,fun x => by rw [eq]; rfl,?_,?_⟩
  · intro x u v
    rw [eq]
    simp [Flow.scaled,slideY,z,stepY_zero u v]
  · intro s x h
    rw [eq]
    change 0 ≤ weight s * (x.2.2 + a * z x - x.2.2)
    rw [add_sub_cancel_left]
    cases s with
    | true =>
      change x ∈ A false at h
      rw [show weight true = 1 from rfl,one_mul]
      apply mul_nonneg m.1.le
      unfold z stepY
      rw [amplitude_zero h,sub_zero]
      exact div_nonneg (amplitude_nn _ _ _ _ _) (by norm_num)
    | false =>
      change x ∈ A true at h
      rw [show weight false = -1 from rfl,neg_one_mul,neg_nonneg]
      apply mul_nonpos_of_nonneg_of_nonpos m.1.le
      unfold z stepY
      rw [amplitude_zero h,zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (amplitude_nn _ _ _ _ _)) (by norm_num)
  · rw [funext eq]
    exact th
  intro i j h same
  have y := congrArg Prod.snd same
  have v : (f i).2.2 = (f j).2.2 := le_antisymm
    (le_of_not_gt fun l => (strict _ _ (bothFlip h) l).ne y.symm)
    (le_of_not_gt fun l => (strict _ _ h l).ne y)
  refine ⟨v,?_⟩
  rw [eq,eq] at same
  rintro ⟨s,u,w,n⟩
  cases s with
  | true => exact n (surviving (G := G) pos m v.ge u w same).2
  | false => exact n (surviving (G := G) pos m v.le w u same.symm).2.symm

end
end Tame.Level
end

/-! ## Intrexagon.SignStops -/
section

/-!
# Closed sets of points forbidden to move in each direction
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear Classical

variable {p t a b c i j k x y z : ℝ} {m : Mode} {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip}
  {δ : ℝ} {u : Z}
variable {s : Bool} {duty : ℝ → ℝ → Option Bool} {E : Set Flow.Times} {A : Set Strip}

/-- At level k the direction assigned to i can depend on its rank. -/
def denied (f : ℝ → Strip) (m : Mode) (E : Set Flow.Times)
    (duty : ℝ → ℝ → Option Bool) (s : Bool) : Set Flow.Times :=
  {w | w ∈ E ∧ (f w.1).2 = (f w.2).2 ∧
    ¬ (Signed m (f w.1).2.2 ∧ duty (f w.1).2.2 w.1 = some s)}

def forbidden (f : ℝ → Strip) (m : Mode) (P Q : Set ℝ)
    (duty : ℝ → ℝ → Option Bool) (s : Bool) : Set Strip :=
  f '' (closure P ∩ closure Q) ∪
    (fun u => f u.1) '' closure (denied f m (bothTests f P Q) duty s)

def broaden (m : Mode) (A : Set Strip) : Set Strip :=
  {x | buffer A x ≤ if m = .plane then |x.2.2| else 0}

def signStops (f : ℝ → Strip) (m : Mode) (P Q : Set ℝ)
    (duty : ℝ → ℝ → Option Bool) (F : Set Strip) (δ : ℝ) (s : Bool) : Set Strip :=
  (F ∪ stillSet δ m) ∪ broaden m (forbidden f m P Q duty s)

theorem broaden_closed (m : Mode) (A : Set Strip) : IsClosed (broaden m A) := by
  apply isClosed_le (buffer_cont _)
  by_cases e : m = .plane
  · simp only [ite_eq_left e]
    exact continuous_snd.snd.abs
  simp only [ite_eq_right e]
  exact continuous_const

theorem broaden_sub (m : Mode) (A : Set Strip) : A ⊆ broaden m A := by
  intro x t
  change buffer A x ≤ _
  rw [buffer_eq t]
  split
  · exact abs_nonneg _
  exact le_rfl

theorem broaden_germ {x} (t : x ∈ A) (nz : ¬ Signed m x.2.2) :
    broaden m A ∈ 𝓝 x := by
  have h : buffer A x < |x.2.2| := by
    rw [buffer_eq t]
    exact abs_pos.mpr fun a => nz (.inl a)
  have p : m = .plane := by cases m <;> first | rfl | exact (nz (.inr rfl)).elim
  filter_upwards [((buffer_cont _).tendsto x).eventually_lt
    (continuous_snd.snd.abs.tendsto x) h] with y hy
  change buffer A y ≤ _
  rw [ite_eq_left p]
  exact hy.le

theorem broaden_off {x} (cl : IsClosed A) (t : x ∉ A) (sg : Signed m x.2.2) :
    x ∉ broaden m A := by
  have p := buffer_pos (show x ∉ closure A by rwa [cl.closure_eq])
  intro u
  change buffer A x ≤ _ at u
  split at u
  · rename_i e
    subst m
    rw [signed_plane sg,abs_zero] at u
    exact p.not_ge u
  exact p.not_ge u

theorem forbidden_closed (tk : Pieces f I P Q) (m : Mode) (duty : ℝ → ℝ → Option Bool) (s : Bool) :
    IsClosed (forbidden f m P Q duty s) := by
  have b : closure P ∩ closure Q ⊆ I :=
    inter_subset_left.trans (closure_minimal tk.first tk.comp.isClosed)
  have c := tk.comp.of_isClosed_subset (isClosed_closure.inter isClosed_closure) b
  have q : closure (denied f m (bothTests f P Q) duty s) ⊆ I ×ˢ I :=
    by
      have w : denied f m (bothTests f P Q) duty s ⊆ bothTests f P Q := fun _ u => u.1
      exact (closure_mono w).trans (pairedReview tk).bounds
  have a := (tk.comp.prod tk.comp).of_isClosed_subset isClosed_closure q
  exact (c.image_of_continuousOn (tk.cont.mono b)).isClosed.union
    (a.image_of_continuousOn (((tk.cont.prodMap tk.cont).mono q).fst)).isClosed

theorem stop_joint (mi : i ∈ closure P) (mj : i ∈ closure Q) :
    f i ∈ signStops f m P Q duty F δ s :=
  Or.inr (broaden_sub _ _ (Or.inl ⟨i,⟨mi,mj⟩,rfl⟩))

theorem stop_assigned (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (z : duty (f i).2.2 i ≠ some s) : f i ∈ signStops f m P Q duty F δ s :=
  Or.inr (broaden_sub _ _ (Or.inr ⟨(i,j),subset_closure ⟨h,eq,fun a => z a.2⟩,rfl⟩))

theorem stop_unsigned (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (z : ¬ Signed m (f i).2.2) : signStops f m P Q duty F δ s ∈ 𝓝 (f i) :=
  mem_of_superset (broaden_germ (A := forbidden f m P Q duty s)
    (Or.inr ⟨(i,j),subset_closure ⟨h,eq,fun a => z a.1⟩,rfl⟩) z) subset_union_right

end
end Tame.Level
end

/-! ## Intrexagon.SignFreedom -/
section

/-!
# A safe direction gives positive room for the displacement
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {t a b d i j z : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip}
  {δ : ℝ} {u v : Z}
variable {s : Bool} {duty : ℝ → ℝ → Option Bool} {E : Set Flow.Times}

/-- The signed inequalities near a limiting comparison also force every
nearby coincidence to stay on the original level. -/
def GermSign (f : ℝ → Strip) (E : Set Flow.Times) (i : ℝ) (s : Bool) : Prop :=
  ∀ j, (i,j) ∈ closure E → (f i).2 = (f j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ E →
      weight s * ((f w.2).2.2 - (f w.1).2.2) ≤ 0 ∧
        ((f w.1).2.2 = (f w.2).2.2 → (f w.1).2.2 = (f i).2.2)

theorem GermSign.safe (h : GermSign f E i s) : safeSign f E i (weight s) :=
  fun j m e => (h j m e).mono fun _ g t => (g t).1

theorem denied_limit (v : Review f I E) (u : (i,j) ∈ closure (denied f m E duty s)) :
    (i,j) ∈ closure E ∧ (f i).2 = (f j).2 := by
  have sub : denied f m E duty s ⊆ E := fun _ a => a.1
  have t := closure_mono sub u
  have h : Tendsto (Prod.map f f) (𝓝[I ×ˢ I] (i,j)) (𝓝 (f i,f j)) :=
    (v.cont.prodMap v.cont) _ (v.bounds t)
  have often : ∃ᶠ w in 𝓝[I ×ˢ I] (i,j), w ∈ denied f m E duty s :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp u).mono
      fun _ a => ⟨a,v.inside (sub a)⟩)
  exact ⟨t,tendsto_nhds_unique_of_frequently_eq h.fst_nhds.snd_nhds h.snd_nhds.snd_nhds
    (often.mono fun _ a => a.2.1)⟩

theorem GermSign.permit (h : GermSign f (bothTests f P Q) i s) (tk : Pieces f I P Q)
    (mi : i ∈ I) (away : i ∉ closure P ∩ closure Q) (sg : Signed m (f i).2.2)
    (d : ∀ᶠ a in 𝓝 i, duty (f i).2.2 a = some s) :
    f i ∉ forbidden f m P Q duty s := by
  rintro (⟨a,u,z⟩|⟨⟨a,b⟩,u,z⟩)
  · obtain rfl : a = i := tk.inj (closure_minimal tk.first tk.comp.isClosed u.1) mi z
    exact away u
  obtain ⟨t,e⟩ := denied_limit (pairedReview tk) u
  obtain rfl : a = i := tk.inj ((pairedReview tk).bounds t).1 mi z
  obtain ⟨w,hw,g,v⟩ := ((mem_closure_iff_frequently.mp u).and_eventually
    ((h _ t e).and (continuous_fst.continuousAt.tendsto.eventually d))).exists
  apply hw.2.2
  rw [(g hw.1).2 (congrArg Prod.snd hw.2.1)]
  exact ⟨sg,v⟩

theorem GermSign.free (h : GermSign f (bothTests f P Q) i s) (tk : Pieces f I P Q)
    (mi : i ∈ I) (away : i ∉ closure P ∩ closure Q) (sg : Signed m (f i).2.2)
    (d : ∀ᶠ a in 𝓝 i, duty (f i).2.2 a = some s)
    (cf : IsClosed F) (off : f i ∉ F) (pos : 0 < δ) :
    ¬ Obstacle (signStops f m P Q duty F δ) (events f (bothTests f P Q)) s (f i) := by
  refine not_or.mpr ⟨?_,(pairedReview tk).noRisk mi (weight_ne s) h.safe⟩
  have cl : IsClosed (signStops f m P Q duty F δ s) :=
    (cf.union (still_closed _ _)).union (broaden_closed _ _)
  rw [cl.closure_eq]
  refine not_or.mpr ⟨not_or.mpr ⟨off,?_⟩,
    broaden_off (forbidden_closed tk _ _ _) (h.permit tk mi away sg d) sg⟩
  rintro ⟨rfl,v⟩
  rw [signed_plane sg,abs_zero] at v
  exact pos.not_ge v

end
end Tame.Level
end

/-! ## Intrexagon.JointChoice -/
section

/-!
# Which choices of direction suffice on one level
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b d i j k x y z L R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {duty : ℝ → ℝ → Option Bool}

def DirectedAt (f : ℝ → Strip) (P Q : Set ℝ) (d : ℝ → Option Bool) (i j : ℝ) : Prop :=
  ∃ s : Bool, d i ≠ some (!s) ∧ d j ≠ some s ∧
    (((∀ᶠ a in 𝓝 i, d a = some s) ∧ GermSign f (bothTests f P Q) i s) ∨
      ((∀ᶠ a in 𝓝 j, d a = some (!s)) ∧ GermSign f (bothTests f P Q) j (!s)))

def DirectLevel (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) (k : ℝ)
    (d : ℝ → Option Bool) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k →
    DirectedAt (Chord.image J K p) P Q d i j

structure TwoRanks (J : Camera) (K : Knot) (p : ℝ) (I P Q : Set ℝ) : Prop where
  tk : Pieces (Chord.image J K p) I P Q
  live : ∀ i ∈ I, front J K p i
  apart : ∀ i ∈ P, i ∉ closure Q
  back : ∀ j ∈ Q, j ∉ closure P

theorem DirectedAt.drives (a : DirectedAt f P Q (duty (f i).2.2) i j)
    (tk : Pieces f I P Q) (h : (i,j) ∈ tests f P Q) (eq : (f i).2 = (f j).2)
    (out : i ∉ closure Q) (back : j ∉ closure P) (sg : Signed m (f i).2.2)
    (cf : IsClosed F) (off : f i ∉ F ∧ f j ∉ F) (pos : 0 < δ) :
    Drives (signStops f m P Q duty F δ) (events f (bothTests f P Q)) (f i) (f j) := by
  obtain ⟨s,u,v,hg⟩ := a
  have w : (i,j) ∈ bothTests f P Q := Or.inl h
  have y := congrArg Prod.snd eq
  refine ⟨s,stop_assigned w eq u,stop_assigned (bothFlip w) eq.symm (by rwa [← y]),?_⟩
  rintro ⟨ob,oc⟩
  rcases hg with ⟨n,z⟩|⟨n,z⟩
  · exact z.free tk (tk.first h.1) (fun a => out a.2) sg n cf off.1 pos ob
  rw [y] at sg n
  exact z.free tk (tk.last h.2.1) (fun a => back a.1) sg n cf off.2 pos oc

theorem JointSweep.original (g : JointSweep M f P Q (signStops f m P Q duty F δ) δ)
    (mi : i ∈ P) (mj : j ∈ Q) (lo : (M (f j)).1 < (M (f i)).1)
    (eq : (M (f i)).2 = (M (f j)).2) :
    (i,j) ∈ tests f P Q ∧ (f i).2 = (f j).2 ∧
      ¬ Drives (signStops f m P Q duty F δ) (events f (bothTests f P Q)) (f i) (f j) := by
  rw [g.height,g.height] at lo
  have x := congrArg Prod.fst eq
  rw [g.horiz,g.horiz] at x
  have h : (i,j) ∈ tests f P Q := ⟨mi,mj,lo,x⟩
  have a := g.old _ _ (Or.inl h) eq
  exact ⟨h,Prod.ext x a.1,a.2⟩

theorem JointSweep.untouched (g : JointSweep M f P Q (signStops f m P Q duty F δ) δ)
    (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (sg : ¬ Signed m (f i).2.2) : (M : Strip → Strip) =ᶠ[𝓝 (f i)] id := by
  filter_upwards [stop_unsigned (F := F) (δ := δ) (duty := duty) (s := true) h eq sg,
    stop_unsigned (F := F) (δ := δ) (duty := duty) (s := false) h eq sg] with x a b
  exact g.fixed _ a b

theorem TwoRanks.clear (v : TwoRanks J K p I P Q)
    (q : ∀ k, Signed m k → ∃ d, DirectLevel J K p P Q k d)
    (cf : IsClosed F) (fr : FreeSigned J K p m (Chord.image J K p) P Q F) :
    ClearsSigned J K p m (Chord.image J K p) I P Q F := by
  classical
  intro δ pos
  have ex (k : ℝ) : ∃ d, Signed m k → DirectLevel J K p P Q k d := by
    by_cases sg : Signed m k
    · obtain ⟨d,h⟩ := q k sg
      exact ⟨d,fun _ => h⟩
    exact ⟨fun _ => none,fun b => (sg b).elim⟩
  choose d hd using ex
  let f := Chord.image J K p
  obtain ⟨M,g⟩ := jointSweep pos f P Q (signStops f m P Q d F δ)
  have fix : EqOn M id (F ∪ stillSet δ m) := fun x a => g.fixed x (Or.inl a) (Or.inl a)
  have pr (i) (mi : i ∈ P) (j) (mj : j ∈ Q) (b : Bond J K p j i)
      (n : ¬ Signed m (ordinate J K p i)) :=
    let h : (i,j) ∈ bothTests f P Q := Or.inl ⟨mi,mj,b.lt,congrArg Prod.fst b.same.symm⟩
    And.intro (g.untouched h b.same.symm n)
      (g.untouched (bothFlip h) b.same (by change ¬ Signed m (ordinate J K p j); rwa [b.on]))
  refine ⟨M,⟨g.appr,g.short,fix.mono subset_union_left,
    fun _ i a b => g.fixed _ (stop_joint a b) (stop_joint a b),
    fun _ _ => g.horiz _,?_,fun L R _ => g.thin L R⟩,pr,
    still_yields (no_lower _ _) (fix.mono subset_union_right)⟩
  intro i mi j mj lo eq
  obtain ⟨test,same,no⟩ := g.original mi mj lo eq
  have b : Bond J K p j i :=
    ⟨v.live _ (v.tk.last mj),v.live _ (v.tk.first mi),same.symm,test.2.2.1⟩
  have n : ¬ Signed m (ordinate J K p i) := by
    intro sg
    exact no ((hd _ sg i mi j mj b rfl).drives (duty := d) v.tk test same
      (v.apart _ mi) (v.back _ mj) sg cf (fr _ mi _ mj b sg) pos)
  obtain ⟨u,w⟩ := pr i mi j mj b n
  exact ⟨u.eq_of_nhds,w.eq_of_nhds,n⟩

end
end Tame.Level
end

/-! ## Intrexagon.FacingSign -/
section

/-!
# Testing directions against the correct side at a cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {u v : Z}
variable {s : Bool} {E : Set Flow.Times} {A : Set Strip}

/-- A sign seen arbitrarily close to i from the specified piece P. -/
def Facing (g : ℝ → ℝ) (P : Set ℝ) (i : ℝ) :=
  ∃ᶠ x in 𝓝 i, x ∈ P ∧ 0 < g x

def HighSafe (J : Camera) (K : Knot) (p k : ℝ) (Q : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ j ∈ closure Q, Bond J K p j i →
    ¬ Minus (orients s (level J K p k)) i ∧ ¬ Facing (orients s (level J K p k)) Q j

/-- s names the high direction. The low mark moves with the opposite sign. -/
def LowSafe (J : Camera) (K : Knot) (p k : ℝ) (P : Set ℝ) (j : ℝ) (s : Bool) :=
  ∀ i ∈ closure P, Bond J K p j i →
    ¬ Plus (orients s (level J K p k)) j ∧ ¬ Facing (orients (!s) (level J K p k)) P i

theorem Facing.plus {g : ℝ → ℝ} (h : Facing g P i) : Plus g i :=
  h.mono fun _ a => a.2

theorem germ_at_rank (hi : front J K p i) (e : ordinate J K p i = k)
    (sep : i ∉ closure Q)
    (rel : ∀ j, (i,j) ∈ closure E → proj J K p i = proj J K p j →
      front J K p j ∧ ¬ Minus (orients s (level J K p k)) i ∧
        ¬ Facing (orients s (level J K p k)) Q j)
    (incl : ∀ w ∈ E, w.1 ∈ Q ∨ w.2 ∈ Q) :
    GermSign (Chord.image J K p) E i s := by
  intro j h y
  obtain ⟨hj,n,b⟩ := rel j h y
  have a : ∀ᶠ u in 𝓝 i, u ∉ Q ∧ 0 ≤ orients s (level J K p k) u :=
    (not_frequently.mp (mt mem_closure_iff_frequently.mpr sep)).and
      ((not_frequently.mp n).mono fun _ m => not_lt.mp m)
  have c : ∀ᶠ u in 𝓝 j, u ∈ Q → orients s (level J K p k) u ≤ 0 :=
    (not_frequently.mp b).mono fun _ m v => not_lt.mp fun z => m ⟨v,z⟩
  filter_upwards [a.prod_nhds c,oriented_bound hi hj k s] with w t r z
  have u := r t.1.2 (t.2 ((incl _ z).resolve_left t.1.1))
  exact ⟨u.1,fun eq => (u.2 eq).trans e.symm⟩

theorem TwoRanks.limit (v : TwoRanks J K p I P Q)
    (h : (i,j) ∈ closure (tests (Chord.image J K p) P Q)) (neq : i ≠ j)
    (eq : proj J K p i = proj J K p j) :
    i ∈ closure P ∧ j ∈ closure Q ∧ Bond J K p j i := by
  obtain ⟨a,b,z⟩ := v.tk.test_limit h
  have u := v.tk.review.bounds h
  exact ⟨a,b,v.live _ u.2,v.live _ u.1,eq.symm,z.lt_of_ne
    (fun e => neq (v.tk.inj u.1 u.2 (Prod.ext e.symm eq)))⟩

theorem flip_limit (h : (i,j) ∈ closure (reversedTests f P Q)) :
    (j,i) ∈ closure (tests f P Q) :=
  (MapsTo.closure (f := Prod.swap) (s := reversedTests f P Q) (t := tests f P Q)
    (fun _ a => a) continuous_swap) h

theorem HighSafe.germ (h : HighSafe J K p k Q i s) (v : TwoRanks J K p I P Q)
    (mi : i ∈ P) (e : ordinate J K p i = k) :
    GermSign (Chord.image J K p) (bothTests (Chord.image J K p) P Q) i s := by
  have sep := v.apart _ mi
  refine germ_at_rank (v.live _ (v.tk.first mi)) e sep ?_ ?_
  · intro j m y
    rw [bothTests,closure_union] at m
    rcases m with a|a
    · have mj := (v.tk.test_limit a).2.1
      have b := (v.limit a (fun z => sep (z.symm ▸ mj)) y).2.2
      exact ⟨b.low,h _ mj b⟩
    exact (sep (v.tk.test_limit (flip_limit a)).2.1).elim
  rintro w (a|a)
  · exact Or.inr a.2.1
  exact Or.inl a.2.1

theorem LowSafe.germ (h : LowSafe J K p k P j s) (v : TwoRanks J K p I P Q)
    (mj : j ∈ Q) (e : ordinate J K p j = k) :
    GermSign (Chord.image J K p) (bothTests (Chord.image J K p) P Q) j (!s) := by
  have sep := v.back _ mj
  refine germ_at_rank (v.live _ (v.tk.last mj)) e sep ?_ ?_
  · intro i m y
    rw [bothTests,closure_union] at m
    rcases m with a|a
    · exact (sep (v.tk.test_limit a).1).elim
    have mi := (v.tk.test_limit (flip_limit a)).1
    have b := (v.limit (flip_limit a) (fun z => sep (z ▸ mi)) y.symm).2.2
    obtain ⟨n,w⟩ := h _ mi b
    exact ⟨b.high,by rwa [orients_not,minus_neg],w⟩
  rintro w (a|a)
  · exact Or.inl a.1
  exact Or.inr a.1

end
end Tame.Level
end

/-! ## Intrexagon.JointMiddle -/
section

/-!
# Simultaneous directions on two exterior intervals and the middle
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {I P Q : Set ℝ} {u v : Z}
variable {s : Bool}

def MiddlePlan (J : Camera) (K : Knot) (p k L l r R : ℝ) :=
  ∃ d, DirectLevel J K p (Ioo l r) (wings L l r R) k d

def WingPlan (J : Camera) (K : Knot) (p k l r : ℝ) (Q : Set ℝ) (s : Bool) :=
  ∀ i ∈ Ioo l r, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k →
    LowSafe J K p k (Ioo l r) j s

def JointPlan (J : Camera) (K : Knot) (p k L l r R : ℝ) (s : Bool) :=
  ∀ i ∈ Ioo l r, ∀ j ∈ wings L l r R, Bond J K p j i → ordinate J K p i = k →
    HighSafe J K p k (wings L l r R) i s ∨ LowSafe J K p k (Ioo l r) j s

def threeDirections (l r : ℝ) (u : Bool) (w : Option Bool) (v : Bool) (x : ℝ) :=
  if x < l then some (!u) else if r < x then some (!v) else w

theorem three_left {u v w} (h : i < l) :
    ∀ᶠ x in 𝓝 i, threeDirections l r u w v x = some (!u) := by
  filter_upwards [Iio_mem_nhds h] with x a
  exact ite_eq_left a

theorem three_right {u v w} (lr : l < r) (h : r < i) :
    ∀ᶠ x in 𝓝 i, threeDirections l r u w v x = some (!v) := by
  filter_upwards [Ioi_mem_nhds h] with x a
  rw [threeDirections,ite_eq_right (lr.trans a).not_gt,ite_eq_left (show r < x from a)]

theorem three_in {u v w} (h : i ∈ Ioo l r) :
    ∀ᶠ x in 𝓝 i, threeDirections l r u w v x = w := by
  filter_upwards [Ioo_mem_nhds h.1 h.2] with x a
  rw [threeDirections,ite_eq_right a.1.not_gt,ite_eq_right a.2.not_gt]

theorem LowSafe.alone {d : ℝ → Option Bool} (h : LowSafe J K p k P j s)
    (v : TwoRanks J K p I P Q) (mj : j ∈ Q) (y : ordinate J K p j = k)
    (a : d i = none) (b : ∀ᶠ x in 𝓝 j, d x = some (!s)) :
    DirectedAt (Chord.image J K p) P Q d i j :=
  ⟨s,by simp [a],by simp [b.self_of_nhds],Or.inr ⟨b,h.germ v mj y⟩⟩

theorem MiddlePlan.separate {u v : Bool}
    (z : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (h : WingPlan J K p k l r (Ico L l) u)
    (g : WingPlan J K p k l r (Ioc r R) v) : MiddlePlan J K p k L l r R := by
  refine ⟨threeDirections l r u none v,?_⟩
  intro i mi j mj b e
  have a := (three_in (u := u) (w := none) (v := v) mi).self_of_nhds
  rcases mj with m|m
  · exact (h i mi j m b e).alone z (Or.inl m) (b.on.trans e) a (three_left m.2)
  exact (g i mi j m b e).alone z (Or.inr m) (b.on.trans e) a
    (three_right (mi.1.trans mi.2) m.1)

theorem MiddlePlan.joint (z : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (h : JointPlan J K p k L l r R s) : MiddlePlan J K p k L l r R := by
  refine ⟨threeDirections l r s (some s) s,?_⟩
  intro i mi j mj b e
  have a := three_in (u := s) (w := some s) (v := s) mi
  have c : ∀ᶠ x in 𝓝 j, threeDirections l r s (some s) s x = some (!s) :=
    mj.elim (fun m => three_left m.2) (fun m => three_right (mi.1.trans mi.2) m.1)
  refine ⟨s,by simp [a.self_of_nhds],by simp [c.self_of_nhds],?_⟩
  exact (h _ mi _ mj b e).imp (fun y => ⟨a,y.germ z mi e⟩)
    (fun y => ⟨c,y.germ z mj (b.on.trans e)⟩)

theorem PairFrame.twoRanks (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) :
    TwoRanks J K p (Icc L R) (Ioo l r) (wings L l r R) := by
  refine ⟨h.pieces,live,(h.ranks live Subset.rfl Subset.rfl).2.2,?_⟩
  intro j m c
  have a := closure_minimal Ioo_subset_Icc_self isClosed_Icc c
  exact m.elim (fun u => u.2.not_ge a.1) (fun u => u.1.not_ge a.2)

theorem PairFrame.coordinated (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (w : MissingMiddle J K p m L l r R)
    (plan : ∀ k, Distinguished J K p m k → MiddlePlan J K p k L l r R) :
    SignedMiddle J K p m L l r R := by
  refine (h.twoRanks live).clear ?_ isClosed_empty (fun _ _ _ _ _ _ => ⟨notMem_empty _,notMem_empty _⟩)
  intro k sg
  by_cases d : Distinguished J K p m k
  · exact plan _ d
  refine ⟨fun _ => none,?_⟩
  intro i mi j mj b e
  subst k
  have z := mj.elim (fun q => (w i mi).1 j q) (fun q => (w i mi).2 j q)
  exact (d ⟨sg,.inr (z.extreme b sg)⟩).elim

end
end Tame.Level
end

/-! ## Intrexagon.SignEnd -/
section

/-!
# When a one-sided sign forces an isolated level on that side
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {p t a b c i x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip} {P : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def AtEnd (P : Set ℝ) (i : ℝ) : Prop :=
  (∀ᶠ x in 𝓝 i, x ∈ P ↔ x < i) ∨ (∀ᶠ x in 𝓝 i, x ∈ P ↔ i < x)

theorem middle_end (lr : l < r) (m : i ∈ ({l,r} : Set ℝ)) : AtEnd (Ioo l r) i := by
  rcases m with a|a
  · rw [a]
    right
    filter_upwards [Iio_mem_nhds lr] with x h
    exact and_iff_left h
  rw [mem_singleton_iff.mp a]
  left
  filter_upwards [Ioi_mem_nhds lr] with x h
  exact and_iff_right h

theorem outer_end (ll : L < l) (lr : l < r) (rr : r < R) (m : i ∈ ({l,r} : Set ℝ)) :
    AtEnd (wings L l r R) i := by
  rcases m with a|a
  · rw [a]
    left
    filter_upwards [Ioo_mem_nhds ll lr] with x h
    exact ⟨fun e => (e.resolve_right fun u => h.2.asymm u.1).2,fun u => Or.inl ⟨h.1.le,u⟩⟩
  rw [mem_singleton_iff.mp a]
  right
  filter_upwards [Ioo_mem_nhds lr rr] with x h
  exact ⟨fun e => (e.resolve_left fun u => h.1.asymm u.2).1,fun u => Or.inr ⟨u,h.2.le⟩⟩

theorem Facing.left (r : Facing h P i) (b : ∀ᶠ x in 𝓝 i, x ∈ P → x < i) : Left h i := by
  intro a ai
  obtain ⟨x,⟨m,y⟩,u,v⟩ := (r.and_eventually (b.and (Ioi_mem_nhds ai))).exists
  exact ⟨x,⟨v,u m⟩,y⟩

theorem Facing.right (r : Facing h P i) (b : ∀ᶠ x in 𝓝 i, x ∈ P → i < x) : Right h i := by
  intro a ai
  obtain ⟨x,⟨m,y⟩,u,v⟩ := (r.and_eventually (b.and (Iio_mem_nhds ai))).exists
  exact ⟨x,⟨u m,v⟩,y⟩

theorem Facing.sole (f : Facing h P i) (c : Continuous h) (z : h i = 0) (e : AtEnd P i)
    (miss : ∀ᶠ x in 𝓝 i, x ∈ P → h x = 0 → ¬ Plus h x) :
    i ∈ pins h w ∧ ¬ Facing (-h) P i := by
  rcases e with e|e
  · have l := f.left (e.mono fun _ a => a.mp)
    obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (e.and miss)
    have pos (x) (m : x ∈ Ioo a i) : 0 < h x := by
      by_contra! n
      obtain ⟨u,⟨xu,ui⟩,y⟩ := l x m.2
      obtain ⟨q,⟨xq,qu⟩,v,_,p⟩ := left_endpoint (t := w) c xu n y
      have t := sub (show q ∈ Ioo a b from ⟨m.1.trans_le xq,qu.trans (ui.trans ib)⟩)
      exact t.2 (t.1.mpr (qu.trans ui)) v p
    refine ⟨pin_left z ai (fun _ m => (pos _ m).ne'),?_⟩
    intro g
    obtain ⟨x,m,y⟩ := g.left (e.mono fun _ a => a.mp) a ai
    exact (pos _ m).asymm (by simpa using y)
  have r := f.right (e.mono fun _ a => a.mp)
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (e.and miss)
  have pos (x) (m : x ∈ Ioo i b) : 0 < h x := by
    by_contra! n
    obtain ⟨u,⟨iu,ux⟩,y⟩ := r x m.1
    obtain ⟨q,⟨uq,qx⟩,v,_,p⟩ := right_endpoint (t := w) c ux y n
    have t := sub (show q ∈ Ioo a b from ⟨ai.trans (iu.trans uq),qx.trans_lt m.2⟩)
    exact t.2 (t.1.mpr (iu.trans uq)) v p
  refine ⟨pin_right z ib (fun _ m => (pos _ m).ne'),?_⟩
  intro g
  obtain ⟨x,m,y⟩ := g.right (e.mono fun _ a => a.mp) b ib
  exact (pos _ m).asymm (by simpa using y)

theorem Facing.pin (f : Facing (orients s h) P i) (c : Continuous h) (z : h i = 0)
    (e : AtEnd P i) (miss : ∀ᶠ x in 𝓝 i, x ∈ P → h x = 0 → ¬ Plus (orients s h) x) :
    i ∈ pins h w ∧ ¬ Facing (orients (!s) h) P i := by
  rw [orients_not]
  cases s with
  | true => exact f.sole c z e miss
  | false =>
    rw [← pins_neg]
    exact f.sole c.neg (by simp [orients,z]) e (miss.mono fun _ a m b => a m (by simpa [orients] using b))

end
end Tame.Level
end

/-! ## Intrexagon.OpenRule -/
section

/-!
# If a direction fails, an endpoint of the opposite piece blocks it
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def OpenRule (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) (s : Bool) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k → ¬ Access J K p k s j i

def Stalls (h : ℝ → ℝ) (P : Set ℝ) (s : Bool) (i : ℝ) (w : ℝ) :=
  i ∈ pins h w ∧ Facing (orients (!s) h) P i ∧ ¬ Facing (orients s h) P i

def FlexibleAt (J : Camera) (K : Knot) (p k i : ℝ) :=
  Tame.Level.Free (layer J k) K p i (proj J K p i).1 (alt J K p i)

theorem OpenRule.shrink {P' Q'} (u : OpenRule J K p k P Q s) (a : P' ⊆ P) (b : Q' ⊆ Q) :
    OpenRule J K p k P' Q' s :=
  fun _ e _ z => u _ (a e) _ (b z)

theorem OpenRule.combine (u : OpenRule J K p k P Q s) (v : OpenRule J K p k P D s) :
    OpenRule J K p k P (Q ∪ D) s :=
  fun i e j z => z.elim (u i e j) (v i e j)

theorem OpenRule.low (u : OpenRule J K p k P Q s) (mi : i ∈ P) (mj : j ∈ Q)
    (b : Bond J K p j i) (e : ordinate J K p i = k)
    (n : ¬ LowSafe J K p k P j s) :
    ∃ c ∈ closure P, c ∉ P ∧ Bond J K p j c ∧ Facing (orients (!s) (level J K p k)) P c := by
  unfold LowSafe at n
  push Not at n
  obtain ⟨c,mc,q,g⟩ := n
  have f := g (not_or.mp (u _ mi _ mj b e)).1
  refine ⟨c,mc,?_,q,f⟩
  intro z
  have r := (not_or.mp (u _ z _ mj q (q.on.symm.trans (b.on.trans e)))).2
  exact r (by simpa only [orients_not,plus_neg] using f.plus)

theorem OpenRule.high (u : OpenRule J K p k P Q s) (mi : i ∈ P) (mj : j ∈ Q)
    (b : Bond J K p j i) (e : ordinate J K p i = k)
    (n : ¬ HighSafe J K p k Q i s) :
    ∃ c ∈ closure Q, c ∉ Q ∧ Bond J K p c i ∧ Facing (orients s (level J K p k)) Q c := by
  unfold HighSafe at n
  push Not at n
  obtain ⟨c,mc,q,g⟩ := n
  have f := g (not_or.mp (u _ mi _ mj b e)).2
  exact ⟨c,mc,fun z => (not_or.mp (u _ mi _ z q e)).1 f.plus,q,f⟩

theorem middle_boundary (m : c ∈ closure (Ioo l r)) (n : c ∉ Ioo l r) :
    c ∈ ({l,r} : Set ℝ) := by
  obtain ⟨a,b⟩ := closure_minimal Ioo_subset_Icc_self isClosed_Icc m
  exact a.eq_or_lt.elim (fun z => Or.inl z.symm)
    (fun u => Or.inr (mem_singleton_iff.mpr (b.eq_or_lt.resolve_right fun v => n ⟨u,v⟩)))

theorem outer_boundary (m : c ∈ closure (wings L l r R)) (n : c ∉ wings L l r R) :
    c ∈ ({l,r} : Set ℝ) := by
  rcases closed_wings m with a|a
  · exact Or.inl (a.2.eq_or_lt.resolve_right fun z => n (Or.inl ⟨a.1,z⟩))
  exact Or.inr (mem_singleton_iff.mpr
    (a.1.eq_or_lt.resolve_right fun z => n (Or.inr ⟨z,a.2⟩)).symm)

theorem mark_at_level (a : AtPlane (layer J k) K p i x y) :
    front J K p i ∧ proj J K p i = (x,k) ∧ alt J K p i = y := by
  have v : front J K p i := on_front (J := layer J k) a
  have x0 := congrArg Prod.fst (on_proj a)
  exact ⟨v,Prod.ext x0 (v.level_iff.mp a.level),on_alt (J := layer J k) a⟩

theorem markers_bond (a : AtPlane (layer J k) K p i x y)
    (b : AtPlane (layer J k) K p j x z) (lt : y < z) :
    Bond J K p i j ∧ ordinate J K p j = k := by
  obtain ⟨f,e,r⟩ := mark_at_level a
  obtain ⟨g,o,t⟩ := mark_at_level b
  exact ⟨⟨f,g,e.trans o.symm,by rwa [r,t]⟩,congrArg Prod.snd o⟩

end
end Tame.Level
end

/-! ## Intrexagon.MatchLevel -/
section

/-!
# Horizontal matching at a flat endpoint of a bad comparison
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z l r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem OpenRule.at_lower (u : OpenRule J K p k P Q s)
    (b : Bond J K p j i) (e : ordinate J K p i = k) (m : Q ∈ 𝓝 j)
    (z : Flat (level J K p k) j) (v : FlexibleAt J K p k j) :
    ∀ᶠ x in 𝓝 i, x ∈ P → level J K p k x = 0 →
      ¬ Plus (orients (!s) (level J K p k)) x := by
  obtain ⟨a,ja,ai⟩ := exists_between b.lt
  have hi := b.high.mark e
  have lo := b.low.mark (b.on.trans e)
  unfold FlexibleAt at v
  rw [b.same] at v lo
  have c := v.cover lo z m (Iio_mem_nhds ja)
  have near := lim_planeSites hi
  have t := ((continuous_fst.tendsto _).comp near).eventually c
  have above := ((continuous_snd.tendsto _).comp near).eventually (lt_mem_nhds ai)
  filter_upwards [t,above,site_pos hi] with x h g f xp z0 plus
  obtain ⟨q,mq,y,my,on⟩ := h
  obtain ⟨r,d⟩ := markers_bond on (site z0 f) (lt_trans (show y < a from my) g)
  exact u x xp q mq r d (Or.inr (by simpa only [orients_not,plus_neg] using plus))

theorem OpenRule.at_higher (u : OpenRule J K p k P Q s)
    (b : Bond J K p j i) (e : ordinate J K p i = k) (m : P ∈ 𝓝 i)
    (z : Flat (level J K p k) i) (v : FlexibleAt J K p k i) :
    ∀ᶠ x in 𝓝 j, x ∈ Q → level J K p k x = 0 →
      ¬ Plus (orients s (level J K p k)) x := by
  obtain ⟨a,ja,ai⟩ := exists_between b.lt
  have hi := b.high.mark e
  have lo := b.low.mark (b.on.trans e)
  unfold FlexibleAt at v
  rw [b.same] at lo
  have c := v.cover hi z m (Ioi_mem_nhds ai)
  have near := lim_planeSites lo
  have t := ((continuous_fst.tendsto _).comp near).eventually c
  have below := ((continuous_snd.tendsto _).comp near).eventually (gt_mem_nhds ja)
  filter_upwards [t,below,site_pos lo] with x h g f xq z0 plus
  obtain ⟨q,mq,y,my,on⟩ := h
  obtain ⟨r,d⟩ := markers_bond (site z0 f) on (lt_trans g (show a < y from my))
  exact u q mq x xq r d (Or.inl plus)

theorem Bond.flex (b : Bond J K p j i) (e : ordinate J K p i = k)
    (v : Chosen (layer J k) K p w) :
    FlexibleAt J K p k j ∨ FlexibleAt J K p k i := by
  have a := b.low.mark (b.on.trans e)
  rw [b.same] at a
  unfold FlexibleAt
  rw [b.same]
  exact v.clean.one_here a (b.high.mark e) b.lt.ne

theorem point_flexible (v : Chosen (layer J k) K p w)
    (a : front J K p c) (b : front J K p j) (d : proj J K p c = proj J K p j)
    (e : ordinate J K p j = k) (ne : alt J K p c ≠ alt J K p j)
    (pin : c ∈ pins (level J K p k) w) : FlexibleAt J K p k j := by
  have z := a.mark ((congrArg Prod.snd d).trans e)
  rw [d] at z
  exact v.clean.free_here z (b.mark e) ne pin

theorem OpenRule.wing_stall (u : OpenRule J K p k (Ioo l r) Q s)
    (lr : l < r) (mj : j ∈ Q) (n : Q ∈ 𝓝 j) (mi : i ∈ Ioo l r)
    (b : Bond J K p j i) (e : ordinate J K p i = k)
    (flat : Flat (level J K p k) j) (free : FlexibleAt J K p k j)
    (bad : ¬ LowSafe J K p k (Ioo l r) j s) :
    ∃ c ∈ ({l,r} : Set ℝ), Bond J K p j c ∧ Stalls (level J K p k) (Ioo l r) s c w := by
  obtain ⟨c,h,t,g,f⟩ := u.low mi mj b e bad
  have ec := g.on.symm.trans (b.on.trans e)
  have mc := middle_boundary h t
  obtain ⟨y,z⟩ := f.pin (w := w) (continuous_signal (layer J k) K p)
    (g.high.level_iff.mpr ec) (middle_end lr mc) (u.at_lower g ec n flat free)
  rw [Bool.not_not] at z
  exact ⟨c,mc,g,y,f,z⟩

end
end Tame.Level
end

/-! ## Intrexagon.NoDoubleStop -/
section

/-!
# A choice which prevents simultaneous obstructions
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def SupportsHigh (J : Camera) (K : Knot) (p k l r : ℝ) (Q : Set ℝ) (s : Bool) :=
  OpenRule J K p k (Ioo l r) Q s ∧
    ∀ i ∈ Ioo l r, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k →
      ¬ LowSafe J K p k (Ioo l r) j s →
        Flat (level J K p k) i ∧ ¬ FlexibleAt J K p k j

theorem OpenRule.flat (u : ∀ s, OpenRule J K p k P Q s)
    (mi : i ∈ P) (mj : j ∈ Q) (b : Bond J K p j i) (e : ordinate J K p i = k) :
    Flat (level J K p k) j ∧ Flat (level J K p k) i := by
  have a : ¬ Far (level J K p k) j i := u true _ mi _ mj b e
  have z : ¬ Far (-(level J K p k)) j i := u false _ mi _ mj b e
  simp only [Far,not_or,plus_neg,minus_neg] at a z
  exact ⟨flat_iff.mpr ⟨a.1,z.1⟩,flat_iff.mpr ⟨z.2,a.2⟩⟩

theorem WingPlan.supports (v : WingPlan J K p k l r Q s)
    (u : OpenRule J K p k (Ioo l r) Q s) : SupportsHigh J K p k l r Q s :=
  ⟨u,fun _ mi _ mj b e n => (n (v _ mi _ mj b e)).elim⟩

theorem SupportsHigh.wide (lr : l < r) (d : Q ⊆ interior D)
    (u : ∀ s, OpenRule J K p k (Ioo l r) D s)
    (avoid : ∀ j ∈ Q, ∀ c ∈ ({l,r} : Set ℝ), Bond J K p j c → ordinate J K p c = k →
      ¬ Stalls (level J K p k) (Ioo l r) s c w) :
    SupportsHigh J K p k l r Q s := by
  have sub := d.trans interior_subset
  refine ⟨(u s).shrink Subset.rfl sub,?_⟩
  intro i mi j mj b e n
  have a := OpenRule.flat u mi (sub mj) b e
  refine ⟨a.2,?_⟩
  intro fr
  obtain ⟨c,mc,g,y⟩ := (u s).wing_stall (w := w) lr (sub mj) (mem_interior_iff_mem_nhds.mp (d mj))
    mi b e a.1 fr n
  exact avoid _ mj _ mc g (g.on.symm.trans (b.on.trans e)) y

theorem SupportsHigh.combine (u : SupportsHigh J K p k l r Q s)
    (v : SupportsHigh J K p k l r D s) : SupportsHigh J K p k l r (Q ∪ D) s :=
  ⟨u.1.combine v.1,fun i mi j m => m.elim (u.2 i mi j) (v.2 i mi j)⟩

theorem PairFrame.not_cut (h : PairFrame f L l r R) (m : j ∈ wings L l r R)
    (n : c ∈ ({l,r} : Set ℝ)) : c ≠ j := by
  have a : c ∈ Icc l r := by
    rcases n with n|n
    · rw [n]; exact left_mem_Icc.mpr h.gap.le
    rw [mem_singleton_iff.mp n]; exact right_mem_Icc.mpr h.gap.le
  rintro rfl
  exact m.elim (fun u => u.2.not_ge a.1) (fun u => u.1.not_ge a.2)

theorem SupportsHigh.joint (u : SupportsHigh J K p k l r (wings L l r R) s)
    (h : PairFrame (Chord.image J K p) L l r R)
    (v : Chosen (layer J k) K p w) : JointPlan J K p k L l r R s := by
  intro i mi j mj b e
  by_cases a : LowSafe J K p k (Ioo l r) j s
  · exact Or.inr a
  left
  obtain ⟨flat,no⟩ := u.2 _ mi _ mj b e a
  have fr := (b.flex e v).resolve_left no
  by_contra n
  obtain ⟨c,mc,out,q,f⟩ := u.1.high mi mj b e n
  have cm := outer_boundary mc out
  have pin := (f.pin (w := w) (continuous_signal (layer J k) K p)
    (q.low.level_iff.mpr (q.on.trans e)) (outer_end h.left h.gap h.right cm)
    (u.1.at_higher q e (Ioo_mem_nhds mi.1 mi.2) flat fr)).1
  have eq := q.same.trans b.same.symm
  apply no (point_flexible v q.low b.low eq (b.on.trans e) _ pin)
  intro z
  exact h.not_cut mj cm (h.inj (h.exterior (closed_wings mc)) (h.pieces.last mj) (Prod.ext z eq))

theorem MiddlePlan.supported (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Chosen (layer J k) K p w)
    (u : SupportsHigh J K p k l r (Ico L l) s)
    (z : SupportsHigh J K p k l r (Ioc r R) s) : MiddlePlan J K p k L l r R :=
  .joint (h.twoRanks live) ((u.combine z).joint h v)

end
end Tame.Level
end

/-! ## Intrexagon.WingReport -/
section

/-!
# The alternatives needed from one covering guard
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def CanMoveWing (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) :=
  ∃ s, OpenRule J K p k P Q s ∧
    ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k → LowSafe J K p k P j s

def WideRules (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) :=
  ∃ D, Q ⊆ interior D ∧ ∀ s, OpenRule J K p k P D s

def TwoDepartures (h : ℝ → ℝ) (P : Set ℝ) :=
  ∀ s, ∃ x ∈ P, 0 < orients s h x

def PairedDepartures (h : ℝ → ℝ) (P : Set ℝ) (b c : ℝ) :=
  ∀ s, Facing (orients s h) P b ∨ Facing (orients s h) P c

structure Resists (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) (b c : ℝ) : Prop where
  on : ordinate J K p b = k
  signs : ∀ s, Facing (orients s (level J K p k)) P b ∨
    proj J K p b = proj J K p c ∧ Facing (orients s (level J K p k)) P c
  far : ∀ j ∈ Q, Bond J K p j c → ordinate J K p c = k →
    ∀ s, Facing (orients s (level J K p k)) P c → proj J K p b = proj J K p c

structure WingReport (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) (b c : ℝ) : Prop where
  tryWing : CanMoveWing J K p k P Q ∨ Resists J K p k P Q b c
  both : ordinate J K p b = k → TwoDepartures (level J K p k) P →
    WideRules J K p k P Q ∨
      CanMoveWing J K p k P Q ∧ ∀ s, ¬ Facing (orients s (level J K p k)) P b

theorem Resists.paired (v : Resists J K p k P Q b c) :
    PairedDepartures (level J K p k) P b c :=
  fun s => (v.signs s).imp_right And.right

theorem PairedDepartures.flip (a : PairedDepartures h P b c) :
    PairedDepartures h P c b := fun s => (a s).symm

theorem PairedDepartures.both (a : PairedDepartures h P b c) : TwoDepartures h P := by
  intro s
  have ex (x) (n : Facing (orients s h) P x) : ∃ i ∈ P, 0 < orients s h i := n.exists
  exact (a s).elim (ex _) (ex _)

theorem WideRules.accept (v : WideRules J K p k (Ioo l r) Q)
    (lr : l < r)
    (a : ∀ c ∈ ({l,r} : Set ℝ), ¬ Stalls (level J K p k) (Ioo l r) s c w) :
    SupportsHigh J K p k l r Q s := by
  obtain ⟨D,d,u⟩ := v
  exact SupportsHigh.wide (w := w) lr d u (fun _ _ _ mc _ _ => a _ mc)

theorem WingReport.apart (u : WingReport J K p k (Ioo l r) Q b c) (lr : l < r)
    (cuts : ({l,r} : Set ℝ) = {b,c}) (ne : proj J K p b ≠ proj J K p c) :
    CanMoveWing J K p k (Ioo l r) Q ∨ ∀ s, SupportsHigh J K p k l r Q s := by
  rcases u.tryWing with z|z
  · exact .inl z
  rcases u.both z.on z.paired.both with ⟨D,d,v⟩|a
  · right
    intro s
    apply SupportsHigh.wide (w := 0) lr d v
    intro j mj i mi f e stall
    rw [cuts] at mi
    rcases mi with a|a
    · subst i
      exact stall.2.2 ((z.signs s).resolve_right (fun a => ne a.1))
    obtain rfl := mem_singleton_iff.mp a
    exact ne (z.far _ mj f e _ stall.2.1)
  exact .inl a.1

theorem CanMoveWing.supports (u : CanMoveWing J K p k (Ioo l r) Q) :
    ∃ s, SupportsHigh J K p k l r Q s := by
  obtain ⟨s,f,y⟩ := u
  exact ⟨s,WingPlan.supports y f⟩

theorem MiddlePlan.easy (tk : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (u : CanMoveWing J K p k (Ioo l r) (Ico L l))
    (v : CanMoveWing J K p k (Ioo l r) (Ioc r R)) : MiddlePlan J K p k L l r R := by
  obtain ⟨_,_,a⟩ := u
  obtain ⟨_,_,b⟩ := v
  exact .separate tk a b

end
end Tame.Level
end

/-! ## Intrexagon.PairedSigns -/
section

/-!
# Choosing compatible signs from the two covering guards
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem PairedDepartures.quiet (v : PairedDepartures h P b c)
    (off : ∀ s, ¬ Facing (orients s h) P b) :
    ∀ s, ∀ i ∈ ({b,c} : Set ℝ), ¬ Stalls h P s i w := by
  rintro s i (u|u) z
  · subst i
    exact off _ z.2.1
  obtain rfl := mem_singleton_iff.mp u
  exact z.2.2 ((v s).resolve_left (off s))

theorem choose_unblocked (h : ℝ → ℝ) (P : Set ℝ)
    (one : l ∈ pins h w → r ∉ pins h w) :
    ∃ s, ∀ i ∈ ({l,r} : Set ℝ), ¬ Stalls h P s i w := by
  by_contra! n
  obtain ⟨i,mi,a⟩ := n true
  obtain ⟨j,mj,b⟩ := n false
  have d : i ≠ j := by
    rintro rfl
    exact a.2.2 b.2.1
  rcases mi with u|u <;> rcases mj with z|z
  · exact d (u.trans z.symm)
  · exact one (u ▸ a.1) ((mem_singleton_iff.mp z) ▸ b.1)
  · exact one (z ▸ b.1) ((mem_singleton_iff.mp u) ▸ a.1)
  exact d ((mem_singleton_iff.mp u).trans (mem_singleton_iff.mp z).symm)

theorem PairFrame.unique_pin (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (v : Chosen (layer J k) K p w) (eq : proj J K p l = proj J K p r)
    (y : ordinate J K p l = k) :
    l ∈ pins (level J K p k) w → r ∉ pins (level J K p k) w := by
  have ml := h.middle (left_mem_Icc.mpr h.gap.le)
  have mr := h.middle (right_mem_Icc.mpr h.gap.le)
  have a := (live _ ml).mark y
  have b := (live _ mr).mark ((congrArg Prod.snd eq.symm).trans y)
  rw [eq] at a
  exact v.clean.distinct a b (fun z => h.gap.ne (h.inj ml mr (Prod.ext z eq)))

theorem WingReport.shared (u : WingReport J K p k (Ioo l r) (Ico L l) l r)
    (z : WingReport J K p k (Ioo l r) (Ioc r R) r l)
    (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Chosen (layer J k) K p w)
    (eq : proj J K p l = proj J K p r)
    (y : ordinate J K p l = k) (d : PairedDepartures (level J K p k) (Ioo l r) l r) :
    MiddlePlan J K p k L l r R := by
  have yr := (congrArg Prod.snd eq.symm).trans y
  obtain ⟨s,a⟩ := choose_unblocked _ (Ioo l r) (h.unique_pin live v eq y)
  rcases u.both y d.both with x|⟨x,f⟩ <;> rcases z.both yr d.both with b|⟨b,g⟩
  · exact .supported h live v (x.accept h.gap a) (b.accept h.gap a)
  · obtain ⟨t,c⟩ := b.supports
    have n := d.flip.quiet (w := w) g t
    rw [pair_comm] at n
    exact .supported h live v (x.accept h.gap n) c
  · obtain ⟨t,c⟩ := x.supports
    exact .supported h live v c (b.accept h.gap (d.quiet (w := w) f t))
  exact .easy (h.twoRanks live) x b

theorem WingReport.choose (u : WingReport J K p k (Ioo l r) (Ico L l) l r)
    (z : WingReport J K p k (Ioo l r) (Ioc r R) r l)
    (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Chosen (layer J k) K p w) :
    MiddlePlan J K p k L l r R := by
  by_cases eq : proj J K p l = proj J K p r
  · rcases u.tryWing with a|a
    · rcases z.tryWing with b|b
      · exact .easy (h.twoRanks live) a b
      exact u.shared z h live v eq ((congrArg Prod.snd eq).trans b.on) b.paired.flip
    exact u.shared z h live v eq a.on a.paired
  rcases u.apart h.gap rfl eq with a|a <;>
    rcases z.apart h.gap (pair_comm _ _) (Ne.symm eq) with b|b
  · exact .easy (h.twoRanks live) a b
  · obtain ⟨s,c⟩ := a.supports
    exact .supported h live v c (b s)
  · obtain ⟨s,c⟩ := b.supports
    exact .supported h live v (a s) c
  exact .supported h live v (a true) (b true)

end
end Tame.Level
end

/-! ## Intrexagon.WingReverse -/
section

/-!
# Reading a report from the other traversal
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}

variable {P' Q' : Set ℝ}

theorem oriented_back (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (i : ℝ) :
    orients s (level J K.back (-p) k) (backwards i) = orients s (level J K p k) i := by
  cases s <;> simp [orients,level,back_signal]

theorem Facing.turn (f : Facing (orients s (level J K p k)) P i)
    (u : MapsTo backwards P P') :
    Facing (orients s (level J K.back (-p) k)) P' (backwards i) := by
  apply (back_cont.tendsto i).frequently
  exact f.mono fun x m => ⟨u m.1,by rw [oriented_back]; exact m.2⟩

theorem Facing.unturn (f : Facing (orients s (level J K.back (-p) k)) P' (backwards i))
    (u : MapsTo backwards P' P) : Facing (orients s (level J K p k)) P i := by
  simpa only [back_twice,neg_neg,back_back] using f.turn u

theorem plus_turn (f : Plus (orients s (level J K p k)) i) :
    Plus (orients s (level J K.back (-p) k)) (backwards i) := by
  apply (back_cont.tendsto i).frequently
  exact f.mono fun x m => by rw [oriented_back]; exact m

theorem LowSafe.unturn (u : LowSafe J K.back (-p) k P' (backwards j) s)
    (a : MapsTo backwards P P') : LowSafe J K p k P j s := by
  intro i mi b
  obtain ⟨n,t⟩ := u _ (a.closure back_cont mi) b.back
  exact ⟨fun p => n (plus_turn p),fun f => t (f.turn a)⟩

theorem OpenRule.unturn (u : OpenRule J K.back (-p) k P' Q' s)
    (a : MapsTo backwards P P') (d : MapsTo backwards Q Q') : OpenRule J K p k P Q s :=
  fun i mi j mj b e n => u _ (a mi) _ (d mj) b.back (by rwa [back_ordinate]) n.back

theorem CanMoveWing.unturn (u : CanMoveWing J K.back (-p) k P' Q')
    (a : MapsTo backwards P P') (d : MapsTo backwards Q Q') : CanMoveWing J K p k P Q := by
  obtain ⟨s,g,f⟩ := u
  exact ⟨s,g.unturn a d,fun _ mi _ mj b e =>
    (f _ (a mi) _ (d mj) b.back (by rwa [back_ordinate])).unturn a⟩

theorem WideRules.unturn (u : WideRules J K.back (-p) k P' Q')
    (a : MapsTo backwards P P') (d : MapsTo backwards Q Q') : WideRules J K p k P Q := by
  obtain ⟨D,v,h⟩ := u
  exact ⟨backwards ⁻¹' D,fun j m => mem_interior_iff_mem_nhds.mpr
      ((back_cont.tendsto j) (mem_interior_iff_mem_nhds.mp (v (d m)))),
    fun s => (h s).unturn a (mapsTo_preimage _ _)⟩

theorem WingReport.unturn (u : WingReport J K.back (-p) k P' Q' (backwards b) (backwards c))
    (a : MapsTo backwards P P') (a' : MapsTo backwards P' P) (d : MapsTo backwards Q Q') :
    WingReport J K p k P Q b c := by
  constructor
  · rcases u.tryWing with h|h
    · exact .inl (h.unturn a d)
    right
    refine ⟨by simpa only [back_ordinate] using h.on,?_,?_⟩
    · intro s
      rcases h.signs s with f|⟨e,f⟩
      · exact .inl (f.unturn a')
      exact .inr ⟨by simpa only [proj_backwards] using e,f.unturn a'⟩
    intro j mj b e s f
    simpa only [proj_backwards] using h.far _ (d mj) b.back (by rwa [back_ordinate]) s (f.turn a)
  intro on two
  have y : TwoDepartures (level J K.back (-p) k) P' := by
    intro s
    obtain ⟨x,m,n⟩ := two s
    exact ⟨_,a m,by rwa [oriented_back]⟩
  rcases u.both (by rwa [back_ordinate]) y with h|⟨h,g⟩
  · exact .inl (h.unturn a d)
  exact .inr ⟨h.unturn a d,fun s f => g s (f.turn a)⟩

theorem WingReport.right (u : WingReport J K.back (-p) k
    (Ioo (backwards r) (backwards l)) (Ico (backwards R) (backwards r)) (backwards r) (backwards l)) :
    WingReport J K p k (Ioo l r) (Ioc r R) r l :=
  u.unturn back_order.mapsTo_Ioo
    (by simpa only [back_back] using back_order.mapsTo_Ioo (a := backwards r) (b := backwards l))
    back_order.mapsTo_Ioc

end
end Tame.Level
end

/-! ## Intrexagon.CoverChoice -/
section

/-!
# What prevents the exterior from moving by itself
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

structure LeftCover (J : Camera) (K : Knot) (p t : ℝ) (m : Mode)
    (k w L l r d R : ℝ) : Prop where
  target : Target J K p L t R
  survey : Survey J K p t m
  signed : Signed m k
  anchor : Chosen (layer J k) K p w
  gap : l < r
  reach : r ≤ d
  finish : d ≤ R
  active : StraddleB J K p m l d

def Clashes (J : Camera) (K : Knot) (p k l r d : ℝ) (s : Bool) :=
  (ordinate J K p l = k ∧ Facing (orients (!s) (level J K p k)) (Ioo l r) l) ∨
    (r = d ∧ ordinate J K p r = k ∧ Facing (orients (!s) (level J K p k)) (Ioo l r) r)

theorem OpenRule.reach (u : OpenRule J K p k (Ioo l d) (Ico L l) s) (rd : r ≤ d)
    (no : ¬ CanMoveWing J K p k (Ioo l r) (Ico L l)) : Clashes J K p k l r d s := by
  have inc : Ioo l r ⊆ Ioo l d := Ioo_subset_Ioo le_rfl rd
  have v := u.shrink inc Subset.rfl
  by_contra n
  apply no
  refine ⟨s,v,?_⟩
  intro i mi j mj b e
  by_contra h
  obtain ⟨c,mc,nc,f,a⟩ := v.low mi mj b e h
  have ec := f.on.symm.trans (b.on.trans e)
  rcases middle_boundary mc nc with t|t
  · subst c
    exact n (Or.inl ⟨ec,a⟩)
  obtain rfl := mem_singleton_iff.mp t
  rcases rd.eq_or_lt with z|z
  · exact n (Or.inr ⟨z,ec,a⟩)
  have lo : l < c := mi.1.trans mi.2
  exact u _ ⟨lo,z⟩ _ mj f ec (Or.inr (by simpa only [orients_not,plus_neg] using a.plus))

theorem LeftCover.ordered (h : LeftCover J K p t m k w L l r d R)
    (mi : i ∈ Ioo l d) (mj : j ∈ Ioo (p-1) l) : Ordered j l i d p :=
  ⟨mj.2,mi.1,mi.2,h.finish.trans_lt h.target.rp,sub_lt_iff_lt_add.mp mj.1⟩

theorem LeftCover.extend (h : LeftCover J K p t m k w L l r d R) :
    Ico L l ⊆ Ioo (p-1) l :=
  fun _ a => ⟨(sub_lt_iff_lt_add.mpr h.target.pl).trans_le a.1,a.2⟩

theorem LeftCover.off (h : LeftCover J K p t m k w L l r d R)
    (ne : ordinate J K p l ≠ k) :
    CanMoveWing J K p k (Ioo l r) (Ico L l) := by
  have z (i) (mi : i ∈ Ioo l d) (j) (mj : j ∈ Ico L l)
      (b : Bond J K p j i) (e : ordinate J K p i = k) :=
    toward_other h.survey h.target (show BPair J K p m l d from
      ⟨h.gap.trans_le h.reach,h.active⟩) h.finish (Ico_subset_Icc_self mj) mi b h.signed e ne
  have rule : ∃ s, OpenRule J K p k (Ioo l d) (Ico L l) s := by
    rcases ne.lt_or_gt with g|g
    · exact ⟨false,fun i u j v b e a => z i u j v b e (Or.inr ⟨sub_neg.mpr g,a⟩)⟩
    exact ⟨true,fun i u j v b e a => z i u j v b e (Or.inl ⟨sub_pos.mpr g,a⟩)⟩
  obtain ⟨s,u⟩ := rule
  by_contra no
  rcases u.reach h.reach no with a|⟨rfl,y,_⟩
  · exact ne a.1
  exact ne (h.active.bond.on.symm.trans y)

theorem Initial.quiet_right (u : Initial (orients s h) l d) (a : ¬ Plus (orients s h) l) :
    ∀ b, ¬ Facing (orients b h) (Ioo l r) l := by
  intro b f
  have z := initial_flat_tail u a
  obtain ⟨x,lx,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp z
  obtain ⟨q,⟨m,v⟩,n⟩ := (f.and_eventually (Iio_mem_nhds lx)).exists
  have y := (orients_zero _ _ _).mp (j (show q ∈ Ioo l x from ⟨m.1,n⟩))
  exact v.ne' ((orients_zero _ _ _).mpr y)

end
end Tame.Level
end

/-! ## Intrexagon.CoverReport -/
section

/-!
# The report supplied by an active guard reaching the other cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem LeftCover.nonfull (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (n : ¬ Full (level J K p k) d l) :
    CanMoveWing J K p k (Ioo l r) (Ico L l) ∧
      ∀ s, ¬ Facing (orients s (level J K p k)) (Ioo l r) l := by
  obtain ⟨s,u,y,a⟩ := active_side (h.active.act e h.signed) n
  have quiet := Initial.quiet_right (r := r) u a
  refine ⟨?_,quiet⟩
  have rule : OpenRule J K p k (Ioo l d) (Ico L l) s := by
    intro i mi j mj f eq g
    have lk := h.active.bond.link f (h.ordered mi (h.extend mj)) e eq
    exact h.survey.absent (h.anchor.initial_guard lk u y g)
  by_contra no
  rcases rule.reach h.reach no with v|⟨rfl,_,v⟩
  · exact quiet _ v.2
  apply n
  have opp : Far (orients (!s) (level J K p k)) r l := Or.inl v.plus
  cases s with
  | true => exact ⟨y,opp⟩
  | false => exact ⟨opp,y⟩

theorem LeftCover.full_rule (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (z : Full (level J K p k) d l)
    (x : ∃ a ∈ Ioo l d, 0 < orients s (level J K p k) a) :
    OpenRule J K p k (Ioo l d) (Ioo (p-1) l) s := by
  obtain ⟨a,ma,y⟩ := x
  intro i mi j mj f eq g
  have lk := h.active.bond.link f (h.ordered mi mj) e eq
  exact h.survey.absent (h.anchor.full_guard lk z g ma y)

theorem LeftCover.wide (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (z : Full (level J K p k) d l)
    (q : TwoDepartures (level J K p k) (Ioo l r)) :
    WideRules J K p k (Ioo l r) (Ico L l) := by
  refine ⟨Ioo (p-1) l,by rw [isOpen_Ioo.interior_eq]; exact h.extend,?_⟩
  intro s
  obtain ⟨x,m,y⟩ := q s
  have a := Ioo_subset_Ioo (le_refl l) h.reach
  exact (h.full_rule (s := s) e z ⟨x,a m,y⟩).shrink a Subset.rfl

theorem LeftCover.resists (h : LeftCover J K p t m k w L l r d R)
    (e : ordinate J K p l = k) (z : Full (level J K p k) d l)
    (no : ¬ CanMoveWing J K p k (Ioo l r) (Ico L l)) :
    Resists J K p k (Ioo l r) (Ico L l) l r := by
  let occurs (s) := ∃ x ∈ Ioo l d, 0 < orients s (level J K p k) x
  have flip (s) (a : occurs s) : Clashes J K p k l r d s :=
    ((h.full_rule (s := s) e z a).shrink Subset.rfl h.extend).reach h.reach no
  have more (s) (a : occurs s) : occurs (!s) := by
    have t (c) (v : Facing (orients (!s) (level J K p k)) (Ioo l r) c) : occurs (!s) := by
      obtain ⟨x,m,y⟩ := v.exists
      exact ⟨x,Ioo_subset_Ioo le_rfl h.reach m,y⟩
    exact (flip s a).elim (fun u => t _ u.2) (fun u => t _ u.2.2)
  have all (s) : occurs s := by
    obtain ⟨x,m,y⟩ := (h.active.act e h.signed).gap
    rcases y.lt_or_gt with a|a
    · have q : occurs false := ⟨x,m,by simpa [orients] using a⟩
      cases s
      · exact q
      exact more false q
    have q : occurs true := ⟨x,m,a⟩
    cases s
    · exact more true q
    exact q
  refine ⟨e,?_,?_⟩
  · intro s
    have v := flip (!s) (all _)
    rw [Clashes,Bool.not_not] at v
    rcases v with g|⟨rfl,_,f⟩
    · exact Or.inl g.2
    exact Or.inr ⟨h.active.bond.same.symm,f⟩
  intro j mj b er s f
  rcases h.reach.eq_or_lt with a|a
  · rw [a]; exact h.active.bond.same.symm
  have rule := h.full_rule (s := !s) e z (all _)
  have miss := (not_or.mp (rule _ ⟨h.gap,a⟩ _ (h.extend mj) b er)).2
  exact (miss (by simpa only [orients_not,minus_neg] using f.plus)).elim

theorem LeftCover.report (h : LeftCover J K p t m k w L l r d R) :
    WingReport J K p k (Ioo l r) (Ico L l) l r := by
  by_cases e : ordinate J K p l = k
  · by_cases z : Full (level J K p k) d l
    · exact ⟨or_iff_not_imp_left.mpr (h.resists e z),fun _ t => .inl (h.wide e z t)⟩
    have u := h.nonfull e z
    exact ⟨.inl u.1,fun _ _ => .inr u⟩
  exact ⟨.inl (h.off e),fun a => (e a).elim⟩

end
end Tame.Level
end

/-! ## Intrexagon.CoverSigned -/
section

/-!
# Completing the signed part of the covering lemma
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}

theorem Guards.plan (g : Guards J K p m L a l t d r R) (rd : r ≤ d)
    (v : Survey J K p t m) (tgt : Target J K p L t R)
    (h : PairFrame (Chord.image J K p) L l r R) (u : Distinguished J K p m k) :
    MiddlePlan J K p k L l r R := by
  by_cases meet : ∃ i ∈ Ioo l r, ordinate J K p i = k
  · obtain ⟨i,mi,y⟩ := meet
    have b := h.pieces.first mi
    obtain ⟨w,ch⟩ := u.chosen v.reg v.levels.1
      ⟨(sub_lt_iff_lt_add.mpr tgt.pl).trans_le b.1,b.2.trans_lt tgt.rp⟩ (tgt.live _ b) y
    have left : LeftCover J K p t m k w L l r d R :=
      ⟨tgt,v,u.1,ch,h.gap,rd,g.dr,g.b⟩
    have right : LeftCover J K.back (-p) (backwards t) m k (backwards w)
        (backwards R) (backwards r) (backwards l) (backwards a) (backwards L) :=
      ⟨tgt.back,v.back,u.1,ch.back,sub_lt_sub_left h.gap _,
        sub_le_sub_left g.al _,sub_le_sub_left g.start _,g.f⟩
    exact left.report.choose right.report.right h tgt.live ch
  exact ⟨fun _ => none,fun i mi _ _ _ e => (meet ⟨i,mi,e⟩).elim⟩

theorem Covered.signed (q : Covered J K p m L l t r R)
    (v : MoveData J K p t m) (z : Target J K p L t R) (ll : L < l) (rr : r < R) :
    SignedMiddle J K p m L l r R := by
  have a := q.missing z v.sur
  obtain ⟨b,d,g,rd⟩ := q
  have h := z.pair v.sur v.sp ll (g.lt.trans g.tr) rr
  exact h.coordinated z.live a fun _ u => g.plan rd v.sur z h u

theorem Covered.finish (q : Covered J K p m L l t r R)
    (v : MoveData J K p t m) (z : Target J K p L t R) (ll : L < l) (rr : r < R)
    (h : FinishMiddle J K p m L l t r R) : Inward J K p L l t r R := by
  have sg := q.signed v z ll rr
  have y := (q.missing z v.sur).weak
  obtain ⟨_,_,g,_⟩ := q
  exact sg.finish y z v.sur v.sp v.dust ll g.lt g.tr rr h

theorem Covered.same_kind (q : Covered J K p m L l t r R)
    (v : MoveData J K p t m) (z : Target J K p L t R) (ll : L < l) (rr : r < R)
    (e : m = .plane → (ordinate J K p l = 0 ↔ ordinate J K p r = 0)) :
    Inward J K p L l t r R := by
  apply q.finish v z ll rr
  intro a
  subst m
  by_cases x : ordinate J K p l = 0
  · exact FinishMiddle.on_line x ((e rfl).mp x) rfl
  exact q.ordinary x (mt (e rfl).mpr x) rfl

end
end Tame.Level
end

/-! ## Intrexagon.CoverClosed -/
section

/-!
# Completing the covering lemma by excluding mixed cuts
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {v : Z}

/-- Strict interleaving would make both guards deficient. If either cut
is ordinary, that guard has full directional access. Thus the guards
must share an endpoint and the two cuts have the same projection. -/
theorem Covered.coincide (q : Covered J K p .plane L l t r R)
    (v : Survey J K p t .plane) (z : Target J K p L t R)
    (n : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    proj J K p l = proj J K p r := by
  obtain ⟨a,d,g,rd⟩ := q
  rcases g.al.eq_or_lt with e|al
  · exact e ▸ g.f.bond.same
  rcases rd.eq_or_lt with e|rd
  · rw [e]
    exact g.b.bond.same.symm
  have lr := g.lt.trans g.tr
  rcases n with x|y
  · exact ((z.guarded_rev v g.start al lr rd g.dr g.f).weak g.b.bond (g.b.ordinary x)).elim
  exact ((z.guarded v g.start al lr rd g.dr g.b).weak g.f.bond (g.f.ordinary y)).elim

theorem Covered.same_level (q : Covered J K p .plane L l t r R)
    (v : Survey J K p t .plane) (z : Target J K p L t R) :
    ordinate J K p l = 0 ↔ ordinate J K p r = 0 := by
  constructor
  · intro a
    by_contra n
    exact n ((congrArg Prod.snd (q.coincide v z (.inr n))).symm.trans a)
  intro a
  by_contra n
  exact n ((congrArg Prod.snd (q.coincide v z (.inl n))).trans a)

theorem covering : CoverMove := by
  intro J K p t m L l r R v z ll rr q
  apply q.same_kind v z.toTarget ll rr
  rintro rfl
  exact q.same_level v.sur z.toTarget

theorem after_cover (short : ShortMove) (upper : UpperMove) : ThreeCases :=
  ⟨covering,short,upper⟩

end
end Tame.Level
end

/-! ## Intrexagon.KeptPlane -/
section

/-!
# A small motion fixing a horizontal plane preserves both sides
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {a b c k x y z r : ℝ} {m : Mode} {g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u : Z}
variable {h : ℝ → ℝ}

variable {V : Set ℝ}

def planes (V : Set ℝ) := {a : Strip | a.2.2 ∈ V}

theorem closed_planes (c : IsClosed V) : IsClosed (planes V) :=
  c.preimage (continuous_snd.snd : Continuous (fun a : Strip => a.2.2))

structure Retains (M : Strip ≃ₜ Strip) (k : ℝ) : Prop where
  fixed : ∀ a : Strip, a.2.2 = k → M a = a
  up : ∀ a : Strip, k < a.2.2 → k < (M a).2.2
  down : ∀ a : Strip, a.2.2 < k → (M a).2.2 < k

theorem retains_of_small (sm : Stack.Small M δ) (fix : ∀ a : Strip, a.2.2 = k → M a = a) :
    Retains M k := by
  have pos : 0 < δ := dist_nonneg.trans_lt (sm 0)
  have cut (a : Strip) (e : (M a).2.2 = k) : a.2.2 = k := by
    have y := M.injective (fix (M a) e)
    exact (congrArg (fun x : Strip => x.2.2) y).symm.trans e
  have bound (a : Strip) : |(M a).2.2 - a.2.2| < δ := by
    have b := sm.snd a
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at b
    exact b.2
  refine ⟨fix,?_,?_⟩
  · rintro ⟨h,x,y⟩ (e : k < y)
    let g (u : ℝ) := (M (h,x,u)).2.2
    have c : Continuous g := (M.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).snd.snd
    have a : k < g (y+δ) := by
      have r : -δ < g (y+δ) - (y+δ) := (abs_lt.mp (bound (h,x,y+δ))).1
      linarith
    change k < g y
    by_contra! n
    obtain ⟨u,m,b⟩ := intermediate_value_Icc (le_add_of_nonneg_right pos.le)
      c.continuousOn (show k ∈ Icc (g y) (g (y+δ)) from ⟨n,a.le⟩)
    exact (e.trans_le m.1).ne' (cut (h,x,u) b)
  rintro ⟨h,x,y⟩ (e : y < k)
  let g (u : ℝ) := (M (h,x,u)).2.2
  have c : Continuous g := (M.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).snd.snd
  have a : g (y-δ) < k := by
    have r : g (y-δ) - (y-δ) < δ := (abs_lt.mp (bound (h,x,y-δ))).2
    linarith
  change g y < k
  by_contra! n
  obtain ⟨u,m,b⟩ := intermediate_value_Icc (sub_le_self y pos.le)
    c.continuousOn (show k ∈ Icc (g (y-δ)) (g y) from ⟨a.le,n⟩)
  exact (m.2.trans_lt e).ne (cut (h,x,u) b)

theorem Retains.iff (h : Retains M k) (a : Strip) : (M a).2.2 = k ↔ a.2.2 = k := by
  constructor
  · intro z
    exact le_antisymm (le_of_not_gt fun lt => (h.up a lt).ne' z)
      (le_of_not_gt fun lt => (h.down a lt).ne z)
  intro z
  rw [h.fixed a z,z]

theorem Retains.nonneg (h : Retains M k) (a : Strip) (e : k ≤ a.2.2) :
    k ≤ (M a).2.2 := e.eq_or_lt.elim (fun g => ((h.iff a).mpr g.symm).symm.le)
      fun g => (h.up a g).le

theorem Retains.nonpos (h : Retains M k) (a : Strip) (e : a.2.2 ≤ k) :
    (M a).2.2 ≤ k := e.eq_or_lt.elim (fun g => ((h.iff a).mpr g).le)
      fun g => (h.down a g).le

end
end Tame.Level
end

/-! ## Intrexagon.ShortFrame -/
section

/-!
# Common data for a short guard and a highest left return
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {w : ℝ}

structure ShortFrame (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (L a l t r R : ℝ) : Prop where
  tgt : Target J K p L t R
  sur : Survey J K p t m
  frame : PairFrame (Chord.image J K p) L l r R
  lt : l < t
  tr : t < r
  la : L ≤ a
  al : a ≤ l
  active : StraddleF J K p m a r
  left : (∃ d ∈ Ico t r, StraddleB J K p m l d) ∨ SideZero (signal J K p) L t
  noF : ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p m i j
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j

theorem Short.frame (u : Short J K p m L a l t d r R) (v : MoveData J K p t m)
    (z : Target J K p L t R) (ll : L < l) (rr : r < R) :
    ShortFrame J K p m L a l t r R :=
  ⟨z,v.sur,z.pair v.sur v.sp ll (u.lt.trans u.tr) rr,u.lt,u.tr,u.start,u.al,u.f,
    .inl ⟨d,⟨u.td,u.gap⟩,u.b⟩,u.noF,u.noB⟩

theorem UpperShort.frame (u : UpperShort J K p m L a l t r R) (v : MoveData J K p t m)
    (z : Target J K p L t R) (ll : L < l) (lt : l < t) (rr : r < R) :
    ShortFrame J K p m L a l t r R := by
  obtain ⟨⟨la,al⟩,⟨tr,_⟩,f⟩ := u.first.mem
  exact ⟨z,v.sur,z.pair v.sur v.sp ll (lt.trans tr) rr,lt,tr,la,al,f,
    u.high.guard.imp_left (fun b => ⟨t,⟨le_rfl,tr⟩,.inl b⟩),u.first.before,u.noB⟩

variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.ranks :
    TwoRanks J K p (Icc L R) (Ioo l r) (wings L l r R) :=
  q.frame.twoRanks q.tgt.live

theorem ShortFrame.right_rule (mi : i ∈ Ioo l r) (mj : j ∈ Ioc r R) :
    Deficient J K p m j i :=
  q.tgt.guarded_rev q.sur q.la (q.al.trans_lt mi.1) mi.2 mj.1 mj.2 q.active

theorem ShortFrame.center : ordinate J K p t = 0 := by
  rw [ordinate,on_proj q.sur.reg.v.mark]

theorem ShortFrame.right_cover (mi : i ∈ Ioo l r) (e : ordinate J K p i = k)
    (u : Distinguished J K p m k) :
    ∃ w, LeftCover J K.back (-p) (backwards t) m k (backwards w)
        (backwards R) (backwards r) (backwards l) (backwards a) (backwards L) := by
  have b := q.frame.pieces.first mi
  obtain ⟨w,ch⟩ := u.chosen q.sur.reg q.sur.levels.1
    ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans_le b.1,b.2.trans_lt q.tgt.rp⟩ (q.tgt.live _ b) e
  exact ⟨w,q.tgt.back,q.sur.back,u.1,ch.back,
    sub_lt_sub_left q.frame.gap _,sub_le_sub_left q.al _,sub_le_sub_left q.la _,q.active⟩

theorem ShortFrame.right_free (mi : i ∈ Ioo l r) (e : ordinate J K p i = k)
    (u : Distinguished J K p m k) (n : ordinate J K p r ≠ k) :
    CanMoveWing J K p k (Ioo l r) (Ioc r R) := by
  obtain ⟨_,g⟩ := q.right_cover mi e u
  apply (g.off (by rwa [back_ordinate])).unturn
  · rintro x ⟨hx,hy⟩; exact ⟨sub_lt_sub_left hy _,sub_lt_sub_left hx _⟩
  rintro x ⟨hx,hy⟩; exact ⟨sub_le_sub_left hy _,sub_lt_sub_left hx _⟩

end
end Tame.Level
end

/-! ## Intrexagon.ShortChoice -/
section

/-!
# Choosing the middle direction away from the left cut level
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {T : Set ℝ}
variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.late (c : IsPreconnected T) (sg : Signed m k)
    (inside : T ⊆ Ioo t r) (e : ∀ i ∈ T, ordinate J K p i = k)
    (gap : ∀ i ∈ T, NonflatGap (level J K p k) l i) :
    ∃ s, MissingSign J K p k s T (Icc L l) ∧
      ∀ i ∈ T, FinalSign J K p k s l i := by
  have zero (i) (mi : i ∈ T) := (q.tgt.live _ (q.frame.pieces.first
    ⟨q.lt.trans (inside mi).1,(inside mi).2⟩)).level_iff.mpr (e _ mi)
  obtain ⟨s,y⟩ := level_final c zero gap
  exact ⟨s,fun i mi j mj b n => q.noF _ mj _ (inside mi)
    (((y i mi).extend mj.2).force sg b (e _ mi) n),y⟩

theorem ShortFrame.early (sg : Signed m k) (u : ordinate J K p l ≠ k)
    (inside : T ⊆ Ioo l t) (e : ∀ i ∈ T, ordinate J K p i = k) :
    ∃ s, MissingSign J K p k s T (Icc L l) := by
  rcases q.left with ⟨d,md,g⟩|z
  · have b : BPair J K p m l d := ⟨q.lt.trans_le md.1,g⟩
    have a (i) (mi : i ∈ T) (j) (mj : j ∈ Icc L l) (f : Bond J K p j i) :=
      toward_other q.sur q.tgt b (md.2.trans q.frame.right).le mj
        ⟨(inside mi).1,(inside mi).2.trans_le md.1⟩ f sg (e _ mi) u
    rcases u.lt_or_gt with n|n
    · exact ⟨false,fun i mi j mj f h => a i mi j mj f (Or.inr ⟨sub_neg.mpr n,h⟩)⟩
    exact ⟨true,fun i mi j mj f h => a i mi j mj f (Or.inl ⟨sub_pos.mpr n,h⟩)⟩
  have zero (i) (mi : i ∈ Ioo L t) : ordinate J K p i = 0 := by
    change alt J K p i * signal J K p i = 0
    rw [z i mi,mul_zero]
  refine ⟨true,fun i mi => ?_⟩
  exact (u ((zero _ ⟨q.frame.left,q.lt⟩).trans
    ((zero _ ⟨q.frame.left.trans (inside mi).1,(inside mi).2⟩).symm.trans (e _ mi)))).elim

theorem ShortFrame.left_choice (c : IsPreconnected T) (sg : Signed m k)
    (u : ordinate J K p l ≠ k) (inside : T ⊆ Ioo l r)
    (e : ∀ i ∈ T, ordinate J K p i = k) (out : t ∉ T) :
    ∃ s, MissingSign J K p k s T (Icc L l) := by
  by_cases late : T ⊆ Ioo t r
  · obtain ⟨s,h,_⟩ := q.late c sg late e fun _ mi => gap_left_of_level
      (q.tgt.live _ (q.frame.middle (left_mem_Icc.mpr q.frame.gap.le))) (inside mi).1 u
    exact ⟨s,h⟩
  obtain ⟨i,mi,n⟩ := not_subset.mp late
  have it : i ≤ t := le_of_not_gt fun b => n ⟨b,(inside mi).2⟩
  apply q.early sg u _ e
  exact fun _ mj => ⟨(inside mj).1,lt_of_not_ge fun tj =>
    out (c.ordConnected.out mi mj ⟨it,tj⟩)⟩

theorem ShortFrame.left_extreme (mi : i ∈ Ioo l r) (mj : j ∈ Icc L l)
    (b : Bond J K p j i) (sg : Signed m (ordinate J K p i))
    (u : ordinate J K p l ≠ ordinate J K p i) (n : t ≠ i) :
    ordinate J K p i ∈ extrema (ordinate J K p) := by
  obtain ⟨s,x⟩ := q.left_choice (T := {i}) isPreconnected_singleton sg u
    (singleton_subset_iff.mpr mi) (by simp) (by simpa using n)
  by_contra c
  have f : Full (level J K p (ordinate J K p i)) j i :=
    full_of_both (nonextreme b.high rfl c)
  apply x i rfl j mj b
  cases s
  · exact f.2
  exact f.1

end
end Tame.Level
end

/-! ## Intrexagon.AwayRight -/
section

/-!
# Moving the exterior beyond the forward guard first
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T V S : Set ℝ}

def rightLow (J : Camera) (K : Knot) (p l r R : ℝ) (V : Set ℝ) :=
  {j ∈ Ioc r R | ordinate J K p j ∉ V ∧ ∃ i ∈ Ioo l r, Bond J K p j i}

def leftHigh (J : Camera) (K : Knot) (p L l r : ℝ) (V : Set ℝ) :=
  {i ∈ Ioo l r | ordinate J K p i ∉ V ∧ ∃ j ∈ Ico L l, Bond J K p j i}

def fixedLeft (f : ℝ → Strip) (L l : ℝ) (V : Set ℝ) :=
  planes V ∪ f '' Icc L l

theorem GermSign.restrict {E B : Set Flow.Times} (h : GermSign f E i s)
    (a : B ⊆ E) : safeSign f B i (weight s) :=
  fun j m e => (h.safe j (closure_mono a m) e).mono fun _ b v => b (a v)

theorem signs_of_weight {E : Set Flow.Times} (h : ∀ T ⊆ S, IsPreconnected T →
    T.Nonempty → ∃ s, ∀ i ∈ T, safeSign f E i (weight s)) : groupSigns f E S := by
  intro T m c
  rcases T.eq_empty_or_nonempty with rfl|w
  · exact .inl (by simp)
  obtain ⟨s,v⟩ := h T m c w
  cases s
  · exact .inr v
  exact .inl v

variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.right_groups (cut : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) :
    groupSigns (Chord.image J K p)
      (reversedTests (Chord.image J K p) (Ioo l r) (wings L l r R)) (rightLow J K p l r R V) := by
  apply signs_of_weight
  rintro T sub c ⟨j,mj⟩
  have ext (y) (my : y ∈ T) : ordinate J K p y ∈ extrema (ordinate J K p) := by
    obtain ⟨w,n,i,mi,b⟩ := sub my
    rw [b.on] at n ⊢
    exact (q.right_rule mi w).extreme b (sg _ n)
  have on := one_value c (fun _ my => q.ranks.live _
    (q.ranks.tk.last (Or.inr (sub my).1))) ext mj
  obtain ⟨_,nv,i,mi,b⟩ := sub mj
  obtain ⟨s,_,move⟩ := q.right_free mi b.on.symm ⟨sg _ nv,.inr (ext _ mj)⟩
    (fun e => nv (e ▸ cut))
  refine ⟨!s,?_⟩
  intro y my
  obtain ⟨u,_,x,mx,z⟩ := sub my
  have low := move _ mx _ u z (z.on.symm.trans (on _ my))
  exact (low.germ q.ranks (Or.inr u) (on _ my)).restrict subset_union_right

theorem ShortFrame.lower_right (cut : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) (cl : IsClosed V) (pos : 0 < δ) :
    ∃ M, LowPartial M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      (rightLow J K p l r R V) (fixedLeft (Chord.image J K p) L l V) δ := by
  have sub : Icc L l ⊆ Icc L R := Icc_subset_Icc le_rfl (q.frame.gap.trans q.frame.right).le
  have cf := (closed_planes cl).union
    (isCompact_Icc.image_of_continuousOn (q.frame.cont.mono sub)).isClosed
  refine q.ranks.tk.low_motion cf pos (fun _ h => q.ranks.tk.last (.inr h.1)) ?_
    (q.right_groups cut sg)
  rintro j ⟨w,n,_⟩
  refine ⟨q.ranks.back j (.inr w),?_⟩
  rintro (v|⟨i,mi,e⟩)
  · exact n v
  exact (mi.2.trans_lt (q.frame.gap.trans w.1)).ne
    (q.frame.inj (sub mi) (q.ranks.tk.last (.inr w)) e)

end
end Tame.Level
end

/-! ## Intrexagon.AwayLimits -/
section

/-!
# After the first motion only the left exterior can be an opponent
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b i j k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}

abbrev RightPass (J : Camera) (K : Knot) (p L l r R : ℝ) (V : Set ℝ) (δ : ℝ)
    (M : Strip ≃ₜ Strip) :=
  LowPartial M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
    (rightLow J K p l r R V) (fixedLeft (Chord.image J K p) L l V) δ

theorem RightPass.left (g : RightPass J K p L l r R V δ M) (mj : j ∈ Icc L l) :
    M (Chord.image J K p j) = Chord.image J K p j :=
  g.fixed (.inr (mem_image_of_mem _ mj))

theorem RightPass.middle (g : RightPass J K p L l r R V δ M) (mi : i ∈ Ioo l r) :
    M (Chord.image J K p i) = Chord.image J K p i :=
  g.lock (subset_closure mi)

theorem RightPass.keeps (g : RightPass J K p L l r R V δ M) (e : ordinate J K p i ∈ V) :
    M (Chord.image J K p i) = Chord.image J K p i :=
  g.fixed (.inl e)

variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.limit_left (g : RightPass J K p L l r R V δ M)
    (cut : ordinate J K p r ∈ V) (mi : i ∈ Ioo l r) (y : ordinate J K p i ∉ V)
    (mj : j ∈ closure (wings L l r R))
    (z : (M (Chord.image J K p j)).1 < (M (Chord.image J K p i)).1)
    (e : (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2) :
    j ∈ Icc L l ∧ Bond J K p j i := by
  have hi := q.ranks.live _ (q.ranks.tk.first mi)
  have hj := q.ranks.live _ (q.frame.exterior (closed_wings mj))
  have b (a : M (Chord.image J K p j) = Chord.image J K p j) : Bond J K p j i := by
    rw [a,g.middle mi] at z e
    exact ⟨hj,hi,e.symm,z⟩
  rcases closed_wings mj with x|x
  · exact ⟨x,b (g.left x)⟩
  rcases x.1.eq_or_lt with eq|lt
  · subst j
    exact (y ((b (g.keeps cut)).on ▸ cut)).elim
  have a : j ∈ Ioc r R := ⟨lt,x.2⟩
  obtain ⟨f,n⟩ := g.remains _ mi _ (.inr a) z e
  exact (n ⟨a,fun u => y ((b f).on ▸ u),i,mi,b f⟩).elim

theorem ShortFrame.safe_left (g : RightPass J K p L l r R V δ M)
    (cut : ordinate J K p r ∈ V) (mi : i ∈ Ioo l r) (y : ordinate J K p i ∉ V)
    (miss : ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i) :
    safeSign (M ∘ Chord.image J K p)
      (tests (M ∘ Chord.image J K p) (Ioo l r) (wings L l r R)) i (weight s) := by
  apply (q.ranks.tk.mapped M).safe (q.ranks.apart _ mi)
  intro j mj z e
  obtain ⟨x,b⟩ := q.limit_left g cut mi y mj z e
  obtain ⟨a,u⟩ := not_or.mp (miss _ x b)
  have hi : ∀ᶠ x in 𝓝 i, 0 ≤ orients s (level J K p k) x :=
    (not_frequently.mp u).mono fun _ n => not_lt.mp n
  have lo : ∀ᶠ x in 𝓝 j, orients s (level J K p k) x ≤ 0 ∧ x < r :=
    ((not_frequently.mp a).mono fun _ n => not_lt.mp n).and
      (gt_mem_nhds (x.2.trans_lt q.frame.gap))
  filter_upwards [hi.prod_nhds lo,oriented_bound b.high b.low k s] with w h r0 test
  have left := test.2.1.resolve_right fun v => h.2.2.not_gt v.1
  rw [Function.comp_apply,Function.comp_apply,g.middle test.1,g.left (Ico_subset_Icc_self left)]
  exact (r0 h.1 h.2.1).1

end
end Tame.Level
end

/-! ## Intrexagon.AwayMiddle -/
section

/-!
# Clearing all levels outside a closed set that contains the cut levels
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T V S : Set ℝ} {N : Strip ≃ₜ Strip}
variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.left_groups (g : RightPass J K p L l r R V δ M)
    (cl : ordinate J K p l ∈ V) (cr : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) (out : t ∉ leftHigh J K p L l r V) :
    groupSigns (M ∘ Chord.image J K p)
      (tests (M ∘ Chord.image J K p) (Ioo l r) (wings L l r R)) (leftHigh J K p L l r V) := by
  apply signs_of_weight
  rintro T sub c ⟨i,mi⟩
  have away (x) (mx : x ∈ T) : ordinate J K p l ≠ ordinate J K p x :=
    fun y => (sub mx).2.1 (y ▸ cl)
  have ext (x) (mx : x ∈ T) : ordinate J K p x ∈ extrema (ordinate J K p) := by
    obtain ⟨b,n,j,mj,u⟩ := sub mx
    exact q.left_extreme b (Ico_subset_Icc_self mj) u (sg _ n) (away _ mx)
      (fun e => out (e.symm ▸ sub mx))
  have on := one_value c (fun _ mx => q.ranks.live _
    (q.ranks.tk.first (sub mx).1)) ext mi
  obtain ⟨s,u⟩ := q.left_choice c (sg _ (sub mi).2.1) (away _ mi)
    (fun _ e => (sub e).1) on (fun a => out (sub a))
  exact ⟨s,fun _ mx => q.safe_left g cr (sub mx).1 (sub mx).2.1 (u _ mx)⟩

theorem ShortFrame.away (cl : ordinate J K p l ∈ V) (cr : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) (out : t ∉ leftHigh J K p L l r V)
    (cv : IsClosed V) (pos : 0 < δ) :
    ∃ M, Cleared M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      Vᶜ (planes V) δ := by
  let f := Chord.image J K p
  have half := half_pos pos
  obtain ⟨M,g⟩ := q.lower_right cr sg cv half
  change RightPass J K p L l r R V (δ/2) M at g
  have free (i) (m : i ∈ leftHigh J K p L l r V) :
      i ∉ closure (wings L l r R) ∧ (M ∘ f) i ∉ planes V := by
    refine ⟨q.ranks.apart _ m.1,?_⟩
    rw [Function.comp_apply,show M (f i) = f i from g.middle m.1]
    exact m.2.1
  obtain ⟨N,w⟩ := (q.ranks.tk.mapped M).submotion (S := leftHigh J K p L l r V) (no_lower _ _) (closed_planes cv) half
    (fun _ h => q.ranks.tk.first h.1) free (q.left_groups g cl cr sg out)
  refine ⟨M.trans N,g.appr.trans w.appr,small_pair g.short w.short,?_,
    fun _ _ mi mj => (w.lock mj).trans (g.lock mi),
    fun i mi => (w.horiz i mi).trans (g.horiz i mi),?_,
    fun L R sub a => w.thin L R sub (g.thin L R sub a)⟩
  · intro x mx
    rw [Homeomorph.trans_apply,show M x = x from g.fixed (.inl mx)]
    exact w.fixed mx
  intro i mi j mj z e
  obtain ⟨u,v,h,b,n⟩ := w.original mi mj z e
  have m := (g.remains _ mi _ mj h b).1
  refine ⟨u.trans (g.middle mi),v.trans m,?_⟩
  intro y
  change ordinate J K p i ∉ V at y
  obtain ⟨x,a⟩ := q.limit_left g cr mi y (subset_closure mj) h b
  have jt : j < l := x.2.lt_of_ne (by
    rintro rfl
    exact y (a.on ▸ cl))
  exact n ⟨mi,y,j,⟨x.1,jt⟩,a⟩

theorem ShortFrame.off_cuts (straight : m = .straight) (pos : 0 < δ) :
    let V : Set ℝ := {0,ordinate J K p l,ordinate J K p r}
    ∃ M, Cleared M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      Vᶜ (planes V) δ := by
  intro V
  refine q.away (by simp [V]) (by simp [V]) (fun _ _ => .inr straight) ?_
    ((finite_singleton _).insert _ |>.insert _ |>.isClosed) pos
  exact fun h => h.2.1 (by simp [V,q.center])

end
end Tame.Level
end

/-! ## Intrexagon.JoinedMoves -/
section

/-!
# Composing comparison motions on reserved horizontal planes
-/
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

/-! ## Intrexagon.FiniteFinish -/
section

/-!
# Reduction to a separate motion for each retained level
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a i k x y L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}

def ClearLevel (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (I P Q : Set ℝ) (k : ℝ) :=
  ∀ M, Retains M k → ∀ V : Set ℝ, IsClosed V → k ∉ V → ∀ δ > 0,
    ∃ N, Cleanup m N (M ∘ Chord.image J K p) I P Q {k} (planes V) δ

def CanOmit (f : ℝ → Strip) (I P Q V : Set ℝ) :=
  ∀ δ > 0, ∃ M, Cleared M f I P Q Vᶜ (planes V) δ

theorem CanOmit.erase (u : CanOmit (Chord.image J K p) I P Q (insert k V))
    (cv : IsClosed V) (n : k ∉ V) (v : ClearLevel J K p .straight I P Q k) :
    CanOmit (Chord.image J K p) I P Q V := by
  intro δ pos
  obtain ⟨M,q⟩ := u (δ/2) (half_pos pos)
  have e : Retains M k := retains_of_small q.short fun _ h => q.fixed (Or.inl h)
  obtain ⟨N,g⟩ := v M e V cv n (δ/2) (half_pos pos)
  have sub : planes V ⊆ planes (insert k V) := fun _ h => Or.inr h
  have un : Vᶜ ⊆ (insert k V)ᶜ ∪ {k} := by
    intro x hx
    by_cases p : x = k
    · exact .inr p
    exact .inl (not_or.mpr ⟨p,hx⟩)
  refine ⟨M.trans N,(Cleanup.join (Cleanup.straight q) g sub un
    (compl_subset_compl.mpr (subset_insert k V)) (singleton_subset_iff.mpr n)).toCleared⟩

theorem CanOmit.finish (u : CanOmit (Chord.image J K p) I P Q V) (fin : V.Finite)
    (rule : ∀ k ∈ V, ClearLevel J K p .straight I P Q k) :
    ClearsSigned J K p .straight (Chord.image J K p) I P Q ∅ := by
  induction V,fin using Set.Finite.induction_on with
  | empty =>
    intro δ pos
    obtain ⟨M,g⟩ := u δ pos
    have e : (∅ : Set ℝ)ᶜ = {y | Signed .straight y} := by ext; simp [Signed]
    exact ⟨M,((Cleanup.straight g).narrow e (empty_subset _)).raw⟩
  | @insert k V n fin ih =>
    exact ih (u.erase fin.isClosed n (rule _ (.inl rfl))) fun i a => rule i (.inr a)

theorem ClearLevel.plane (v : ClearLevel J K p .plane I P Q 0) :
    ClearsSigned J K p .plane (Chord.image J K p) I P Q ∅ := by
  intro δ pos
  obtain ⟨M,g⟩ := v (Homeomorph.refl Strip) ⟨fun _ _ => rfl,fun _ e => e,fun _ e => e⟩
    ∅ isClosed_empty (notMem_empty _) δ pos
  have e : ({0} : Set ℝ) = {y | Signed .plane y} := by ext; simp [Signed]
  change Cleanup .plane M (Chord.image J K p) I P Q {0} (planes ∅) δ at g
  exact ⟨M,(g.narrow e (empty_subset _)).raw⟩

def MiddleLevel (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R k : ℝ) :=
  ClearLevel J K p m (Icc L R) (Ioo l r) (wings L l r R) k

def cutLevels (J : Camera) (K : Knot) (p l r : ℝ) : Set ℝ :=
  {0,ordinate J K p l,ordinate J K p r}

theorem ShortFrame.by_levels (q : ShortFrame J K p m L a l t r R)
    (each : ∀ k ∈ cutLevels J K p l r, Signed m k → MiddleLevel J K p m L l r R k) :
    SignedMiddle J K p m L l r R := by
  cases m
  · exact CanOmit.finish (V := cutLevels J K p l r) (fun _ pos => q.off_cuts rfl pos)
      (((finite_singleton _).insert _).insert _) fun k mk => each k mk (.inr rfl)
  exact ClearLevel.plane (each 0 (.inl rfl) (.inl rfl))

end
end Tame.Level
end

/-! ## Intrexagon.LeanSide -/
section

/-!
# Reading the two one-sided inequalities after a motion
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b i j k x y z : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q : Set ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def Leans (f : ℝ → Strip) (k : ℝ) (P : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ᶠ x in 𝓝 i, x ∈ P → 0 ≤ weight s * ((f x).2.2 - k)

def Follows (f g : ℝ → Strip) (P : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ᶠ x in 𝓝 i, x ∈ P → 0 ≤ weight s * ((g x).2.2 - (f x).2.2)

theorem Leans.follows (a : Leans f k P i s) (z : Follows f g P i s) :
    Leans g k P i s := by
  filter_upwards [a,z] with x h n m
  linarith only [h m,n m]

theorem Retains.lean (q : Retains M k) (live : front J K p i)
    (z : ∀ᶠ x in 𝓝 i, x ∈ P → 0 ≤ orients s (level J K p k) x) :
    Leans (M ∘ Chord.image J K p) k P i s := by
  filter_upwards [z,near_ordinate (k := k) live] with x g h v
  have y := g v
  cases s with
  | true =>
    have a : k ≤ ordinate J K p x := not_lt.mp fun b => y.not_gt (h.2.mpr b)
    simp only [weight,↓reduceIte,one_mul,sub_nonneg]
    exact q.nonneg _ a
  | false =>
    simp [orients] at y
    have a : ordinate J K p x ≤ k := not_lt.mp fun b => y.not_gt (h.1.mpr b)
    simp only [weight,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_nonneg,sub_nonpos]
    exact q.nonpos _ a

theorem Retains.positive (q : Retains M k) (live : front J K p i)
    (z : ¬ Minus (orients s (level J K p k)) i) :
    Leans (M ∘ Chord.image J K p) k P i s :=
  q.lean live ((not_frequently.mp z).mono fun _ n _ => not_lt.mp n)

theorem Retains.negative (q : Retains M k) (live : front J K p i)
    (z : ¬ Facing (orients s (level J K p k)) P i) :
    Leans (M ∘ Chord.image J K p) k P i (!s) := by
  apply q.lean live
  rw [orients_not]
  filter_upwards [not_frequently.mp z] with x n m
  exact neg_nonneg.mpr (not_lt.mp fun w => n ⟨m,w⟩)

theorem Leans.pair (a : Leans f k P i s) (b : Leans f k Q j (!s)) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), w.1 ∈ P → w.2 ∈ Q →
      weight s * ((f w.2).2.2 - (f w.1).2.2) ≤ 0 ∧
      ((f w.1).2.2 = (f w.2).2.2 → (f w.1).2.2 = k) := by
  filter_upwards [a.prod_nhds b] with w u m n
  have y := u.1 m
  have z := u.2 n
  cases s <;> simp [weight] at y z ⊢ <;> constructor <;> intros <;> linarith

end
end Tame.Level
end

/-! ## Intrexagon.TiltTest -/
section

/-!
# The tests for moving either point of a remaining comparison
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def Objection (f : ℝ → Strip) (i j : ℝ) :=
  (f j).1 < (f i).1 ∧ (f i).2 = (f j).2

structure Ranks (f : ℝ → Strip) (I P Q : Set ℝ) : Prop where
  tk : Pieces f I P Q
  apart : ∀ i ∈ P, i ∉ closure Q
  back : ∀ j ∈ Q, j ∉ closure P

def UpOK (f : ℝ → Strip) (k : ℝ) (P Q : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ j ∈ closure Q, Objection f i j → Leans f k P i s ∧ Leans f k Q j (!s)

def DownOK (f : ℝ → Strip) (k : ℝ) (P Q : Set ℝ) (j : ℝ) (s : Bool) :=
  ∀ i ∈ closure P, Objection f i j → Leans f k P i s ∧ Leans f k Q j (!s)

theorem Objection.on (u : Objection f i j) : (f j).2.2 = (f i).2.2 :=
  congrArg Prod.snd u.2.symm

theorem Objection.tests (u : Objection f i j) (mi : i ∈ P) (mj : j ∈ Q) :
    (i,j) ∈ Flow.tests f P Q := ⟨mi,mj,u.1,congrArg Prod.fst u.2⟩

theorem Ranks.map (z : Ranks f I P Q) (M : Strip ≃ₜ Strip) :
    Ranks (M ∘ f) I P Q := ⟨z.tk.mapped M,z.apart,z.back⟩

theorem TwoRanks.map (z : TwoRanks J K p I P Q) (M : Strip ≃ₜ Strip) :
    Ranks (M ∘ Chord.image J K p) I P Q := ⟨z.tk.mapped M,z.apart,z.back⟩

theorem Ranks.objection (z : Ranks f I P Q)
    (h : (i,j) ∈ closure (tests f P Q)) (neq : i ≠ j) (eq : (f i).2 = (f j).2) :
    Objection f i j := by
  have u := z.tk.review.bounds h
  exact ⟨(z.tk.test_limit h).2.2.lt_of_ne
    (fun e => neq (z.tk.inj u.1 u.2 (Prod.ext e.symm eq))),eq⟩

theorem UpOK.germ (h : UpOK f k P Q i s) (z : Ranks f I P Q)
    (mi : i ∈ P) (e : (f i).2.2 = k) : GermSign f (bothTests f P Q) i s := by
  intro j m y
  rw [bothTests,closure_union] at m
  have sep := z.apart _ mi
  have a := m.resolve_right fun v => sep (z.tk.test_limit (flip_limit v)).2.1
  have mj := (z.tk.test_limit a).2.1
  obtain ⟨u,v⟩ := h _ mj (z.objection a (fun g => sep (g.symm ▸ mj)) y)
  have n : ∀ᶠ x in 𝓝 i, x ∉ Q := not_frequently.mp (mt mem_closure_iff_frequently.mpr sep)
  filter_upwards [u.pair v,continuous_fst.continuousAt.tendsto.eventually n] with w t r b
  have q := b.resolve_right fun c => r c.2.1
  exact (t q.1 q.2.1).imp_right fun eq a => (eq a).trans e.symm

theorem DownOK.germ (h : DownOK f k P Q j s) (z : Ranks f I P Q)
    (mj : j ∈ Q) (e : (f j).2.2 = k) : GermSign f (bothTests f P Q) j (!s) := by
  intro i m y
  rw [bothTests,closure_union] at m
  have sep := z.back _ mj
  have a := flip_limit (m.resolve_left fun v => sep (z.tk.test_limit v).1)
  have mi := (z.tk.test_limit a).1
  obtain ⟨u,v⟩ := h _ mi (z.objection a (fun g => sep (g ▸ mi)) y.symm)
  have n : ∀ᶠ x in 𝓝 j, x ∉ P := not_frequently.mp (mt mem_closure_iff_frequently.mpr sep)
  have w : Leans f k P i (!(!s)) := by simpa using u
  filter_upwards [v.pair w,continuous_fst.continuousAt.tendsto.eventually n] with x t r b
  have q := b.resolve_left fun c => r c.1
  exact (t q.2.1 q.1).imp_right fun eq a => (eq a).trans e.symm

end
end Tame.Level
end

/-! ## Intrexagon.KeptTest -/
section

/-!
# Comparisons on a retained plane have their original marks and signs
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c i j k z r : ℝ} {f : ℝ → Strip} {I P Q : Set ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}

theorem Retains.original (u : Retains M k)
    (b : Objection (M ∘ f) i j) (e : ((M ∘ f) i).2.2 = k) :
    Objection f i j ∧ (f i).2.2 = k ∧ (f j).2.2 = k := by
  have hi := (u.iff _).mp e
  have hj := (u.iff _).mp (b.on.trans e)
  refine ⟨?_,hi,hj⟩
  simpa only [Objection,Function.comp_apply,u.fixed _ hi,u.fixed _ hj] using b

theorem Retains.bond (u : Retains M k)
    (hi : front J K p i) (hj : front J K p j)
    (b : Objection (M ∘ Chord.image J K p) i j)
    (e : ((M ∘ Chord.image J K p) i).2.2 = k) :
    Bond J K p j i ∧ ordinate J K p i = k := by
  obtain ⟨r,h,_⟩ := u.original b e
  exact ⟨⟨hj,hi,r.2.symm,r.1⟩,h⟩

theorem TwoRanks.in_first (v : TwoRanks J K p I P Q) (a : i ∈ closure P) :
    front J K p i := v.live _ (closure_minimal v.tk.first v.tk.comp.isClosed a)

theorem TwoRanks.in_last (v : TwoRanks J K p I P Q) (a : j ∈ closure Q) :
    front J K p j := v.live _ (closure_minimal v.tk.last v.tk.comp.isClosed a)

theorem HighSafe.up (b : HighSafe J K p k Q i s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mi : i ∈ P) (e : ordinate J K p i = k) :
    UpOK (M ∘ Chord.image J K p) k P Q i s := by
  intro j mj c
  have f := (u.bond (v.live _ (v.tk.first mi)) (v.in_last mj) c ((u.iff _).mpr e)).1
  obtain ⟨a,z⟩ := b j mj f
  exact ⟨u.positive f.high a,u.negative f.low z⟩

theorem LowSafe.down (b : LowSafe J K p k P j s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mj : j ∈ Q) (e : ordinate J K p j = k) :
    DownOK (M ∘ Chord.image J K p) k P Q j s := by
  intro i mi c
  have f := (u.bond (v.in_first mi) (v.live _ (v.tk.last mj)) c
    (c.on.symm.trans ((u.iff _).mpr e))).1
  obtain ⟨a,z⟩ := b i mi f
  exact ⟨by simpa using u.negative f.high z,u.positive f.low (by rwa [orients_not,minus_neg])⟩

theorem HighSafe.retained (b : HighSafe J K p k Q i s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mi : i ∈ P) (e : ordinate J K p i = k) :
    let f := M ∘ Chord.image J K p
    GermSign f (bothTests f P Q) i s :=
  (b.up u v mi e).germ (v.map M) mi ((u.iff _).mpr e)

theorem LowSafe.retained (b : LowSafe J K p k P j s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mj : j ∈ Q) (e : ordinate J K p j = k) :
    let f := M ∘ Chord.image J K p
    GermSign f (bothTests f P Q) j (!s) :=
  (b.down u v mj e).germ (v.map M) mj ((u.iff _).mpr e)

end
end Tame.Level
end

/-! ## Intrexagon.MarkedSigns -/
section

/-!
# Allowing motion in selected directions at a single level
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {t a b c d i j k x z r : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}

def atHeight (k : ℝ) (d : ℝ → Option Bool) (a : ℝ) :=
  if a = k then d else (fun _ => none)

def guardSet (f : ℝ → Strip) (I : Set ℝ) (V : Set ℝ) (d : ℝ → Option Bool) (s : Bool) :=
  planes V ∪ f '' (I \ interior {i | d i = some s})

def stopsAt (m : Mode) (f : ℝ → Strip) (I P Q V : Set ℝ) (k δ : ℝ)
    (d : ℝ → Option Bool) (s : Bool) :=
  signStops f m P Q (atHeight k d) (guardSet f I V d s) δ s

theorem guard_closed (v : Pieces f I P Q) (c : IsClosed V) (d : ℝ → Option Bool) (s : Bool) :
    IsClosed (guardSet f I V d s) :=
  (closed_planes c).union
    ((v.comp.diff isOpen_interior).image_of_continuousOn (v.cont.mono sdiff_subset)).isClosed

theorem guard_open (v : Pieces f I P Q) (n : k ∉ V) (mi : i ∈ I)
    (e : (f i).2.2 = k) (d : ∀ᶠ x in 𝓝 i, duty x = some s) :
    f i ∉ guardSet f I V duty s := by
  rintro (u|⟨j,⟨mj,w⟩,z⟩)
  · exact n (e ▸ (show (f i).2.2 ∈ V from u))
  obtain rfl := v.inj mj mi z
  exact w (mem_interior_iff_mem_nhds.mpr d)

theorem guard_stop (mi : i ∈ I) (a : duty i ≠ some s) :
    f i ∈ stopsAt m f I P Q V k δ duty s :=
  Or.inl (Or.inl (Or.inr ⟨i,⟨mi,fun t => a (interior_subset t)⟩,rfl⟩))

theorem GermSign.moves (u : GermSign f (bothTests f P Q) i s)
    (z : Ranks f I P Q) (mi : i ∈ I) (out : i ∉ closure P ∩ closure Q)
    (e : (f i).2.2 = k) (sg : Signed m k) (d : ∀ᶠ x in 𝓝 i, duty x = some s)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ¬ Obstacle (stopsAt m f I P Q V k δ duty) (events f (bothTests f P Q)) s (f i) := by
  apply u.free (duty := atHeight k duty) z.tk mi out (by rwa [e])
    (by simpa only [atHeight,e,↓reduceIte] using d) (guard_closed z.tk c duty s)
    (guard_open z.tk n mi e d) pos

theorem DirectedAt.moves (a : DirectedAt f P Q duty i j)
    (z : Ranks f I P Q) (mi : i ∈ P) (mj : j ∈ Q)
    (b : Objection f i j) (e : (f i).2.2 = k) (sg : Signed m k)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    Drives (stopsAt m f I P Q V k δ duty) (events f (bothTests f P Q)) (f i) (f j) := by
  obtain ⟨s,u,v,h⟩ := a
  refine ⟨s,guard_stop (z.tk.first mi) u,guard_stop (z.tk.last mj) v,?_⟩
  rintro ⟨o,r⟩
  rcases h with ⟨d,g⟩|⟨d,g⟩
  · exact g.moves z (z.tk.first mi) (fun a => z.apart i mi a.2) e sg d c n pos o
  exact g.moves z (z.tk.last mj) (fun a => z.back j mj a.1) (b.on.trans e) sg d c n pos r

end
end Tame.Level
end

/-! ## Intrexagon.SingleHeight -/
section

/-!
# Keeping the comparison data on every other level
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {t a b c d i j k x y z l : ℝ} {m : Mode} {f : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V S : Set ℝ}
variable {duty : ℝ → Option Bool}

abbrev SelectSweep (m : Mode) (M : Strip ≃ₜ Strip) (f : ℝ → Strip)
    (I P Q V : Set ℝ) (k δ : ℝ) (d : ℝ → Option Bool) :=
  JointSweep M f P Q (stopsAt m f I P Q V k δ d) δ

variable (e : SelectSweep m M f I P Q V k δ duty)
include e

theorem SelectSweep.point (mi : i ∈ I) (d : duty i = none) : M (f i) = f i :=
  e.fixed _ (guard_stop mi (by simp [d])) (guard_stop mi (by simp [d]))

theorem SelectSweep.sign (mi : i ∈ I) (d : duty i ≠ some (!s)) :
    0 ≤ weight s * ((M (f i)).2.2 - (f i).2.2) :=
  e.toward s _ (guard_stop mi d)

theorem SelectSweep.follows (u : S ⊆ I)
    (d : ∀ᶠ x in 𝓝 i, x ∈ S → duty x ≠ some (!s)) :
    Follows f (M ∘ f) S i s :=
  d.mono fun _ h m => e.sign (u m) (h m)

theorem SelectSweep.original (mi : i ∈ P) (mj : j ∈ Q)
    (b : Objection (M ∘ f) i j) :
    Objection f i j ∧
      ¬ Drives (stopsAt m f I P Q V k δ duty) (events f (bothTests f P Q)) (f i) (f j) := by
  obtain ⟨l,y⟩ := b
  have x := congrArg Prod.fst y
  simp only [Function.comp_apply,e.horiz,e.height] at l x
  have t : (i,j) ∈ tests f P Q := ⟨mi,mj,l,x⟩
  have a := e.old _ _ (Or.inl t) y
  exact ⟨⟨l,Prod.ext x a.1⟩,a.2⟩

theorem SelectSweep.other (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (z : (f i).2.2 ≠ k) : M (f i) = f i := by
  have c (s : Bool) : f i ∈ stopsAt m f I P Q V k δ duty s :=
    stop_assigned h eq (by simp [atHeight,z])
  exact e.fixed _ (c _) (c _)

theorem SelectSweep.preserves : Preserves m f P Q M := by
  intro i mi j mj l y u
  have c (i j) (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
      (z : ¬ Signed m (f i).2.2) : (M : Strip → Strip) =ᶠ[𝓝 (f i)] id := by
    have w (s : Bool) : stopsAt m f I P Q V k δ duty s ∈ 𝓝 (f i) :=
      stop_unsigned h eq z
    filter_upwards [w true,w false] with x a b using e.fixed _ a b
  have h : (i,j) ∈ bothTests f P Q := Or.inl (Objection.tests ⟨l,y⟩ mi mj)
  exact ⟨c i j h y u,c j i (bothFlip h) y.symm (by rwa [← congrArg Prod.snd y])⟩

theorem SelectSweep.keeps : EqOn M id (planes V ∪ stillSet δ m) := by
  intro x u
  have c (s : Bool) : x ∈ stopsAt m f I P Q V k δ duty s :=
    Or.inl (u.imp_left Or.inl)
  exact e.fixed _ (c _) (c _)

end
end Tame.Level
end

/-! ## Intrexagon.SelectedMove -/
section

/-!
# Removing a specified family of adverse comparisons without creating new ones
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {a b c d i j k y L l R : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}
variable {select : ℝ → ℝ → Prop}

def SelectPlan (f : ℝ → Strip) (P Q : Set ℝ) (k : ℝ)
    (select : ℝ → ℝ → Prop) (d : ℝ → Option Bool) :=
  ∀ i ∈ P, ∀ j ∈ Q, Objection f i j → (f i).2.2 = k →
    DirectedAt f P Q d i j ∨ (¬ select i j ∧ d i = none ∧ d j = none)

structure Filtered (m : Mode) (M : Strip ≃ₜ Strip) (f : ℝ → Strip)
    (I P Q V : Set ℝ) (k δ : ℝ) (select : ℝ → ℝ → Prop) : Prop
    extends Cleanup m M f I P Q ∅ (planes V) δ where
  removed : ∀ i ∈ P, ∀ j ∈ Q, Objection (M ∘ f) i j → (f i).2.2 = k → ¬ select i j

theorem SelectSweep.apply_plan (e : SelectSweep m M f I P Q V k δ duty)
    (tk : Ranks f I P Q) (sg : Signed m k)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ)
    (h : SelectPlan f P Q k select duty) :
    Filtered m M f I P Q V k δ select := by
  have still (i) (mi : i ∈ P) (j) (mj : j ∈ Q) (b : Objection (M ∘ f) i j)
      (y : (f i).2.2 = k) : ¬ select i j ∧ duty i = none ∧ duty j = none := by
    obtain ⟨a,g⟩ := e.original mi mj b
    exact (h _ mi _ mj a y).resolve_left (fun u => g (u.moves tk mi mj a y sg c n pos))
  refine ⟨⟨⟨e.appr,e.short,e.keeps.mono subset_union_left,
    fun _ _ i j => e.fixed _ (stop_joint i j) (stop_joint i j),fun _ _ => e.horiz _,
    ?_,fun L R _ => e.thin _ _⟩,e.preserves,e.keeps.mono subset_union_right⟩,
    fun i mi j mj b y => (still i mi j mj b y).1⟩
  intro i mi j mj l a
  have b : Objection (M ∘ f) i j := ⟨l,a⟩
  by_cases y : (f i).2.2 = k
  · obtain ⟨_,u,v⟩ := still i mi j mj b y
    exact ⟨e.point (tk.tk.first mi) u,e.point (tk.tk.last mj) v,notMem_empty _⟩
  have g := (e.original mi mj b).1
  have w : (i,j) ∈ bothTests f P Q := Or.inl (g.tests mi mj)
  exact ⟨e.other w g.2 y,e.other (bothFlip w) g.2.symm (g.on.trans_ne y),notMem_empty _⟩

theorem SelectPlan.move (h : SelectPlan f P Q k select duty)
    (tk : Ranks f I P Q) (sg : Signed m k) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, SelectSweep m M f I P Q V k δ duty ∧ Filtered m M f I P Q V k δ select := by
  obtain ⟨M,e⟩ := jointSweep pos f P Q (stopsAt m f I P Q V k δ duty)
  change SelectSweep m M f I P Q V k δ duty at e
  exact ⟨M,e,e.apply_plan tk sg c n pos h⟩

end
end Tame.Level
end

/-! ## Intrexagon.FilterFinish -/
section

/-!
# Combining selective motions at a single height
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k x y z l : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {duty : ℝ → Option Bool}
variable {select : ℝ → ℝ → Prop}

theorem Filtered.old (u : Filtered m M f I P Q V k δ select) (mi : i ∈ P)
    (mj : j ∈ Q) (b : Objection (M ∘ f) i j) :
    M (f i) = f i ∧ M (f j) = f j ∧ Objection f i j := by
  obtain ⟨x,y,_⟩ := u.remains _ mi _ mj b.1 b.2
  exact ⟨x,y,by simpa only [Objection,Function.comp_apply,x,y] using b⟩

theorem Filtered.finish (u : Filtered m M f I P Q V k δ select)
    (a : ∀ i ∈ P, ∀ j ∈ Q, Objection f i j → (f i).2.2 = k → select i j) :
    Cleanup m M f I P Q {k} (planes V) δ := by
  refine ⟨⟨u.appr,u.short,u.fixed,fun _ => u.lock (empty_subset _),u.horiz,?_,u.thin⟩,
    u.preserves,u.still⟩
  intro i mi j mj l y
  have b : Objection (M ∘ f) i j := ⟨l,y⟩
  obtain ⟨x,z,v⟩ := u.old mi mj b
  exact ⟨x,z,fun e => u.removed _ mi _ mj b e (a i mi j mj v e)⟩

theorem Filtered.then_finish (u : Filtered m M f I P Q V k (δ/2) select)
    (v : Cleanup m N (M ∘ f) I P Q {k} (planes V) (δ/2)) :
    Cleanup m (M.trans N) f I P Q {k} (planes V) δ :=
  u.toCleanup.join v Subset.rfl subset_union_right (empty_subset _) Subset.rfl

def Entire (f : ℝ → Strip) (P Q : Set ℝ) (k : ℝ) (d : ℝ → Option Bool) :=
  ∀ i ∈ P, ∀ j ∈ Q, Objection f i j → (f i).2.2 = k → DirectedAt f P Q d i j

theorem Entire.move (h : Entire f P Q k duty)
    (tk : Ranks f I P Q) (sg : Signed m k) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, Cleanup m M f I P Q {k} (planes V) δ := by
  have q : SelectPlan f P Q k (fun _ _ => True) duty := fun _ a _ b x y => .inl (h _ a _ b x y)
  obtain ⟨M,_,g⟩ := q.move tk sg c n pos
  exact ⟨M,g.finish fun _ _ _ _ _ _ => trivial⟩

theorem TwoRanks.entire (v : TwoRanks J K p I P Q) (sg : Signed m k)
    (plan : ∀ M, Retains M k → ∃ d, ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i →
      ordinate J K p i = k → DirectedAt (M ∘ Chord.image J K p) P Q d i j) :
    ClearLevel J K p m I P Q k := by
  intro M u V c n δ pos
  obtain ⟨d,h⟩ := plan M u
  have q : Entire (M ∘ Chord.image J K p) P Q k d := by
    intro i mi j mj b e
    obtain ⟨z,a⟩ := u.bond (v.live _ (v.tk.first mi)) (v.live _ (v.tk.last mj)) b e
    exact h i mi j mj z a
  exact q.move (v.map M) sg c n pos

end
end Tame.Level
end

/-! ## Intrexagon.UniformGuards -/
section

/-!
# A guard forces the lower mark of a one-sided comparison to be flat
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem ShortFrame.right_flat (q : ShortFrame J K p m L a l t r R)
    (side : UniformSide J K p s (Icc L R)) (mi : i ∈ Ioo l r) (mj : j ∈ Ioc r R)
    (b : Bond J K p j i) (y : ordinate J K p i = 0) : Flat (level J K p 0) j := by
  have z : BPair J K.back (-p) m (backwards r) (backwards a) :=
    ⟨sub_lt_sub_left (q.al.trans_lt q.frame.gap) _,q.active⟩
  exact unturn_flat (z.uniform_flat q.tgt.back q.sur.back
    ⟨sub_le_sub_left mj.2 _,sub_lt_sub_left mj.1 _⟩
    ⟨sub_lt_sub_left mi.2 _,sub_lt_sub_left (q.al.trans_lt mi.1) _⟩
    (sub_le_sub_left q.la _) (side.turn.restrict (sub_le_sub_left mj.2 _)
      (sub_le_sub_left q.la _)) b.back ((back_ordinate _ _ _ _).trans y))

end
end Tame.Level
end

/-! ## Intrexagon.NearShort -/
section

/-!
# Local hypotheses shared by the short-guard and upper-cut cases
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k y z L l r R : ℝ} {m : Mode} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}

structure NearShort (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t r R : ℝ) : Prop
    extends ShortFrame J K p m L a l t r R where
  arc : ClearArc J K p L t R
  share : ∀ i ∈ Icc L R, Shares (signal J K p) t i
  before : (∃ d ∈ Ico t r, StraddleB J K p m l d) ∨
    ∀ j ∈ Ico L t, Flat (signal J K p) j
  distinct : proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l) ∨
    (UpperCut J K p L l t ∧ Recurs (signal J K p) L t R ∧ Recurs (-signal J K p) L t R)

theorem Short.near (u : Short J K p m L a l t d r R) (v : MoveData J K p t m)
    (z : Secluded J K p L t R) (ll : L < l) (rr : r < R)
    (diff : proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l)) :
    NearShort J K p m L a l t r R :=
  ⟨u.frame v z.toTarget ll rr,z.toClearArc,z.share,.inl ⟨d,⟨u.td,u.gap⟩,u.b⟩,diff.imp_right Or.inl⟩

theorem UpperShort.near (u : UpperShort J K p m L a l t r R) (v : MoveData J K p t m)
    (z : Stable J K p L t R) (ll : L < l) (lt : l < t) (rr : r < R) :
    NearShort J K p m L a l t r R := by
  have h := u.frame v z.toTarget ll lt rr
  exact ⟨h,z.toClearArc,z.share,
    u.high.guard.imp (fun b => ⟨t,⟨le_rfl,h.tr⟩,.inl b⟩) z.flat_left,.inr (.inr ⟨u.high,z.positive,z.negative⟩)⟩

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.gap (it : i < t) (tj : t < j) :
    NonflatGap (level J K p k) i j := by
  by_cases e : k = 0
  · rw [e,level_zero]
    exact gap_at (q.arc.v.not_flat q.arc.fail) it tj
  exact ⟨t,⟨it,tj⟩,fun y =>
    e ((((q.tgt.live t ⟨q.tgt.lt.le,q.tgt.tr.le⟩).level_iff.mp y).symm).trans q.center)⟩

theorem NearShort.flat (side : UniformSide J K p s (Icc L R)) :
    FlatErrors J K p (Ioo l r) (wings L l r R) := by
  intro j mj i mi b y
  rcases mj with h|h
  case inr => exact q.right_flat side mi h b y
  exact q.arc.left_flat q.sur q.lt q.frame.right q.share q.before q.noF side h mi b y

end
end Tame.Level
end

/-! ## Intrexagon.FlatMiddle -/
section

/-!
# Removing the central level whenever the center has just one sign
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x z L l r R : ℝ} {m : Mode} {I P : Set ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem UniformSide.low (side : UniformSide J K p s I)
    (cl : closure P ⊆ I) (z : Flat (level J K p 0) j) : LowSafe J K p 0 P j s := by
  intro i mi _
  have flat : Flat (orients s (level J K p 0)) j := by
    cases s
    · exact z.neg
    exact z
  refine ⟨(flat_iff.mp flat).1,fun h => side _ (cl mi) ?_⟩
  simpa only [orients_not,plus_neg] using h.plus

theorem WingPlan.together (v : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (sg : Signed m k) (h : WingPlan J K p k l r (wings L l r R) s) :
    ClearLevel J K p m I (Ioo l r) (wings L l r R) k := by
  apply v.entire sg
  intro M u
  let d := threeDirections l r s none s
  refine ⟨d,?_⟩
  intro i mi j mj b e
  have a := (three_in (u := s) (w := none) (v := s) mi).self_of_nhds
  have q : ∀ᶠ x in 𝓝 j, d x = some (!s) :=
    mj.elim (fun t => three_left t.2) (fun t => three_right (mi.1.trans mi.2) t.1)
  exact ⟨s,by simp [d,a],by simp [q.self_of_nhds],
    Or.inr ⟨q,(h i mi j mj b e).retained u v mj (b.on.trans e)⟩⟩

theorem NearShort.central (q : NearShort J K p m L a l t r R)
    (miss : t ∉ bothSet (signal J K p)) : MiddleLevel J K p m L l r R 0 := by
  obtain ⟨s,side⟩ := q.arc.one_sign q.share miss
  apply WingPlan.together (s := s) q.ranks (.inl rfl)
  exact fun _ mi _ mj b e => side.low
    (closure_minimal q.ranks.tk.first q.ranks.tk.comp.isClosed) (q.flat side _ mj _ mi b e)

end
end Tame.Level
end

/-! ## Intrexagon.ShortInterior -/
section

/-!
# Separating the one-sign central case and reducing the other levels
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {u v : Z}
variable {h : ℝ → ℝ}

def Nonquiet (J : Camera) (K : Knot) (p t k : ℝ) :=
  k = 0 → t ∈ bothSet (signal J K p)

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.weak : WeakMiddle J K p m L l r R := by
  intro i mi
  refine ⟨?_,fun j mj => (q.right_rule mi mj).only⟩
  intro j mj
  rcases lt_trichotomy i t with it|rfl|ti
  · rcases q.left with ⟨d,md,g⟩|z
    · exact (q.tgt.guarded q.sur mj.1 mj.2 mi.1 (it.trans_le md.1)
        (md.2.trans q.frame.right).le g).only
    exact central_hit (z _ ⟨q.frame.left.trans mi.1,it⟩)
  · exact central_hit q.arc.v.zero
  exact q.tgt.only_left mj.1 (mj.2.trans mi.1) (mi.2.trans q.frame.right).le
    (q.noF _ (Ico_subset_Icc_self mj) _ ⟨ti,mi.2⟩)

theorem NearShort.no_center (u : Nonquiet J K p t k) (y : ordinate J K p i = k)
    (mj : j ∈ Icc L l ∪ Icc r R) (b : Bond J K p j i) : t ≠ i := by
  rintro rfl
  have c : CompletePair J K p m j t :=
    Or.inr ⟨Or.inl q.center,by
      rw [q.center,level_zero]
      exact full_of_both (u (y.symm.trans q.center))⟩
  have n := c.hard b q.arc.v
  exact mj.elim (fun x => q.arc.left _ ⟨x.1,x.2.trans_lt q.lt⟩ n)
    (fun x => q.arc.right _ ⟨q.tr.trans_le x.1,x.2⟩ n)

theorem NearShort.coincidence (u : Nonquiet J K p t k) (y : ordinate J K p l = k)
    (e : proj J K p l = proj J K p r) : UpperCut J K p L l t :=
  (((q.distinct.resolve_left (fun n => n e))).resolve_left fun z =>
    z.2 (u (y.symm.trans z.1))).1

theorem NearShort.inward (v : MoveData J K p t m)
    (sg : SignedMiddle J K p m L l r R) (h : FinishMiddle J K p m L l t r R) :
    Inward J K p L l t r R :=
  sg.finish q.weak q.tgt q.sur v.sp v.dust q.frame.left q.lt q.tr q.frame.right h

theorem NearShort.by_nonquiet
    (each : ∀ k ∈ cutLevels J K p l r, Signed m k → Nonquiet J K p t k →
      MiddleLevel J K p m L l r R k) : SignedMiddle J K p m L l r R := by
  apply q.by_levels
  intro k mk sg
  by_cases u : Nonquiet J K p t k
  · exact each k mk sg u
  obtain ⟨rfl,n⟩ := not_imp.mp u
  exact q.central n

end
end Tame.Level
end

/-! ## Intrexagon.EarlyHinge -/
section

/-!
# Two obstructions at the left cut force a forbidden hinge
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def HingeFree (J : Camera) (K : Knot) (p k L l t r R : ℝ) (s : Bool) :=
  ∀ i ∈ Ioo l t, ∀ j ∈ wings L l r R,
    Bond J K p l i → Bond J K p j l → ordinate J K p l = k →
      Left (orients s (level J K p k)) l →
      Right (orients (!s) (level J K p k)) l → False

structure EarlyGuide (J : Camera) (K : Knot) (p k L l t r R : ℝ) (s : Bool) : Prop where
  rule : OpenRule J K p k (Ioo l t) (Ico L l) s
  start : Initial (orients s (level J K p k)) l r
  clear : HingeFree J K p k L l t r R s

theorem different_gap (z : Right (orients (!s) h) l) (li : l < i) :
    NonflatGap (orients s h) l i := by
  obtain ⟨x,m,p⟩ := z i li
  rw [orients_not,Pi.neg_apply,neg_pos] at p
  exact ⟨x,m,p.ne⟩

theorem departures_full (a : Left (orients s h) l) (b : Right (orients (!s) h) l) :
    Full h j l := by
  have z := a.plus
  have w := b.plus
  cases s <;> simp [orients] at z w
  · exact ⟨Or.inr z,Or.inr ((minus_neg _ _).mpr w)⟩
  exact ⟨Or.inr w,Or.inr ((minus_neg _ _).mpr z)⟩

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.hinge (u : Distinguished J K p m k) (md : d ∈ Ico t r)
    (g : StraddleB J K p m l d) (init : Initial (orients s (level J K p k)) l d) :
    HingeFree J K p k L l t r R s := by
  intro i mi j mj f b y left right
  rcases mj with h|h
  case inr =>
    exact q.noB l ⟨le_rfl,q.lt⟩ j (Ioc_subset_Icc_self h)
      (b.act y u.1 (active_of_full (departures_full left right) (q.gap q.lt (q.tr.trans h.1))))
  obtain ⟨w,ch⟩ := u.chosen q.sur.reg q.sur.levels.1
    ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans q.frame.left,
      (q.frame.gap.trans q.frame.right).trans q.tgt.rp⟩ b.high y
  have id' := mi.2.trans_le md.1
  have dr := md.2.trans q.frame.right
  have pa : p < j+1 := q.tgt.pl.trans_le (by gcongr; exact h.1)
  have ma := b.low.mark (b.on.trans y)
  have mh := f.high.mark (f.on.symm.trans y)
  have md' := g.bond.low.mark (g.bond.on.trans y)
  rw [b.same] at ma
  rw [← f.same] at mh
  rw [g.bond.same] at md'
  have ld := q.lt.trans_le md.1
  have bound := ch.hinge_side q.sur.absent h.2 mi.1 id' (dr.trans q.tgt.rp) pa ma
    (b.high.mark y) mh md' b.lt f.lt g.bond.lt left right
    (init.2 d ⟨ld,le_rfl⟩ init.1) (fun _ m => q.tgt.live _
      ⟨(q.frame.left.trans m.1).le,(m.2.trans (id'.trans dr)).le⟩)
  obtain ⟨x,mx,pos⟩ := init.2 i ⟨mi.1,id'.le⟩ (different_gap right mi.1)
  exact pos.not_ge (bound.2 x mx)

end
end Tame.Level
end

/-! ## Intrexagon.EarlyDirection -/
section

/-!
# Choosing the early sign including the first block of the cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem initial_positive (c : Continuous h) (z : 0 < h l) (lr : l < r) :
    Initial h l r := by
  have pos (j) (lj : l < j) : ∃ x ∈ Ioo l j, 0 < h x :=
    ((show ∀ᶠ x in 𝓝[>] l, x ∈ Ioo l j from Ioo_mem_nhdsGT lj).and
      (((c.tendsto l).eventually (lt_mem_nhds z)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,m,y⟩ := pos r lr
  exact ⟨⟨x,m,y.ne'⟩,fun j mj _ => pos _ mj.1⟩

theorem initial_toward (live : front J K p l) (e : ordinate J K p l ≠ k)
    (lr : l < r) :
    ∃ s, Initial (orients s (level J K p k)) l r ∧
      ∀ j i, Access J K p k s j i → Allowed (level J K p k) j i (ordinate J K p l - k) := by
  have c := continuous_signal (layer J k) K p
  have a := (near_ordinate (k := k) live).self_of_nhds
  rcases e.lt_or_gt with n|n
  · exact ⟨false,initial_positive c.neg (neg_pos.mpr (a.2.mpr n)) lr,
      fun _ _ h => .inr ⟨sub_neg.mpr n,h⟩⟩
  exact ⟨true,initial_positive c (a.1.mpr n) lr,fun _ _ h => .inl ⟨sub_pos.mpr n,h⟩⟩

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.initial_rule (u : Distinguished J K p m k) (md : d ∈ Ico t r)
    (g : StraddleB J K p m l d) (y : ordinate J K p l = k)
    (init : Initial (orients s (level J K p k)) l d)
    (av : Far (orients s (level J K p k)) d l) :
    EarlyGuide J K p k L l t r R s := by
  refine ⟨?_,extend_initial init md.2.le,q.hinge u md g init⟩
  intro i mi j mj b e a
  have z := q.tgt.interlace mj.1 mj.2 mi.1 (mi.2.trans_le md.1) (md.2.trans q.frame.right).le
    b g.bond
  have w : Shared J K p j l i d k m :=
    ⟨z,u.1,y,e,u.chosen q.sur.reg q.sur.levels.1
      ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans q.frame.left,
        (q.frame.gap.trans q.frame.right).trans q.tgt.rp⟩ g.bond.high y⟩
  exact q.sur.absent (w.initial init av a)

theorem NearShort.guide (u : Distinguished J K p m k) :
    ∃ s, EarlyGuide J K p k L l t r R s := by
  have live := q.tgt.live l q.frame.cuts.1
  rcases q.before with ⟨d,md,g⟩|z
  · by_cases e : ordinate J K p l = k
    · rcases g.act e u.1 with h|h
      · exact ⟨true,q.initial_rule u md g e h.1 h.2⟩
      exact ⟨false,q.initial_rule u md g e h.1 h.2⟩
    obtain ⟨s,v,w⟩ := initial_toward live e q.frame.gap
    refine ⟨s,?_,v,fun _ _ _ _ _ _ h => (e h).elim⟩
    intro i mi j mj b h a
    exact toward_other q.sur q.tgt ⟨q.lt.trans_le md.1,g⟩ (md.2.trans q.frame.right).le
      (Ico_subset_Icc_self mj) ⟨mi.1,mi.2.trans_le md.1⟩ b u.1 h e (w _ _ a)
  obtain ⟨s,init⟩ : ∃ s, Initial (orients s (level J K p k)) l r := by
    rcases initial_choice (q.gap (k := k) q.lt q.tr) with a|a
    · exact ⟨true,a⟩
    exact ⟨false,a⟩
  have zero (x) (m : x ∈ Ico L t) (h : ordinate J K p x = k) : k = 0 := by
    rw [← h]
    change alt J K p x * signal J K p x = 0
    rw [(z _ m).self_of_nhds,mul_zero]
  refine ⟨s,?_,init,?_⟩
  · intro i mi j mj _ h
    have im : i ∈ Ico L t := ⟨(q.frame.left.trans mi.1).le,mi.2⟩
    rw [zero i im h]
    exact flat_denies (by rw [level_zero]; exact z _ ⟨mj.1,mj.2.trans q.lt⟩)
      (by rw [level_zero]; exact z _ im)
  intro i mi j mj _ _ y w _
  have m : l ∈ Ico L t := ⟨q.frame.left.le,q.lt⟩
  rw [zero l m y,level_zero] at w
  cases s
  · exact (flat_iff.mp (z l m).neg).1 w.plus
  exact (flat_iff.mp (z l m)).1 w.plus

end
end Tame.Level
end

/-! ## Intrexagon.CurrentLevel -/
section

/-!
# Reading original marks on the surviving comparison fibers
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c i j k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {select : ℝ → ℝ → Prop}

structure Clash (f : ℝ → Strip) (k : ℝ) (P Q : Set ℝ) (i j : ℝ) : Prop where
  first : i ∈ P
  last : j ∈ Q
  bad : Objection f i j
  on : (f i).2.2 = k

theorem Clash.low (x : Clash f k P Q i j) : (f j).2.2 = k := x.bad.on.trans x.on

theorem Clash.otherLow (x : Clash f k P Q i j) (b : Objection f i a) (ma : a ∈ Q) :
    Clash f k P Q i a := ⟨x.first,ma,b,x.on⟩

theorem Clash.otherHigh (x : Clash f k P Q i j) (b : Objection f a j) (ma : a ∈ P) :
    Clash f k P Q a j := ⟨ma,x.last,b,b.on.symm.trans x.low⟩

theorem Clash.old (x : Clash (M ∘ f) k P Q i j) (h : Filtered m M f I P Q V k δ select) :
    Clash f k P Q i j := by
  obtain ⟨u,_,y⟩ := h.old x.first x.last x.bad
  exact ⟨x.first,x.last,y,(congrArg (fun z : Strip => z.2.2) u).symm.trans x.on⟩

theorem Clash.kept (x : Clash (M ∘ f) k P Q i j) (h : Filtered m M f I P Q V k δ select) :
    ¬ select i j := h.removed _ x.first _ x.last x.bad (x.old h).on

abbrev MClash (f : ℝ → Strip) (k L l r R i j : ℝ) :=
  Clash f k (Ioo l r) (wings L l r R) i j

structure Current (J : Camera) (K : Knot) (p k L l r R : ℝ) (f : ℝ → Strip) : Prop where
  ranks : Ranks f (Icc L R) (Ioo l r) (wings L l r R)
  read : ∀ i j, MClash f k L l r R i j →
    f i = Chord.image J K p i ∧ f j = Chord.image J K p j
  ends : ∀ i ∈ ({l,r} : Set ℝ), (f i).2.2 = k → f i = Chord.image J K p i

theorem PairFrame.current (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (u : Retains M k) :
    Current J K p k L l r R (M ∘ Chord.image J K p) := by
  have w (i) (e : (M (Chord.image J K p i)).2.2 = k) : M (Chord.image J K p i) =
      Chord.image J K p i := u.fixed _ ((u.iff _).mp e)
  exact ⟨(h.twoRanks live).map M,fun _ _ a => ⟨w _ a.on,w _ a.low⟩,fun i _ => w i⟩

theorem Current.after (h : Current J K p k L l r R f)
    (frame : PairFrame (Chord.image J K p) L l r R)
    (g : Filtered m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ select) :
    Current J K p k L l r R (M ∘ f) := by
  refine ⟨h.ranks.map M,?_,?_⟩
  · intro i j c
    obtain ⟨u,v,_⟩ := g.old c.first c.last c.bad
    obtain ⟨x,y⟩ := h.read _ _ (c.old g)
    exact ⟨u.trans x,v.trans y⟩
  intro i mi e
  have a := frame.joints i mi
  have b : (M ∘ f) i = f i := g.lock (empty_subset _) i a.1 a.2
  rw [b] at e ⊢
  exact h.ends i mi e

end
end Tame.Level
end

/-! ## Intrexagon.ReadingCurrent -/
section

/-!
# Comparisons at actual marks and at a limiting opponent
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}
variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.read_pair (h : Current J K p k L l r R f) (a : MClash f k L l r R i j) :
    Bond J K p j i ∧ ordinate J K p i = k := by
  obtain ⟨x,y⟩ := h.read i j a
  have b := a.bad
  have e := a.on
  unfold Objection at b
  rw [x,y] at b
  rw [x] at e
  exact ⟨⟨q.ranks.live _ (q.ranks.tk.last a.last),q.ranks.live _ (q.ranks.tk.first a.first),
    b.2.symm,b.1⟩,e⟩

theorem NearShort.read_low (h : Current J K p k L l r R f) (a : MClash f k L l r R i j)
    (mx : x ∈ closure (wings L l r R)) (u : Objection f i x) :
    Bond J K p x i ∧ ordinate J K p i = k := by
  by_cases low : x ∈ wings L l r R
  · exact q.read_pair h (a.otherLow u low)
  have y := h.ends _ (outer_boundary mx low) (u.on.trans a.on)
  have b := q.read_pair h a
  unfold Objection at u
  rw [(h.read _ _ a).1,y] at u
  exact ⟨⟨q.ranks.in_last mx,b.1.high,u.2.symm,u.1⟩,b.2⟩

theorem NearShort.read_high (h : Current J K p k L l r R f) (a : MClash f k L l r R i j)
    (mx : x ∈ closure (Ioo l r)) (u : Objection f x j) :
    Bond J K p j x ∧ ordinate J K p x = k := by
  by_cases high : x ∈ Ioo l r
  · exact q.read_pair h (a.otherHigh u high)
  have y := h.ends _ (middle_boundary mx high) (u.on.symm.trans a.low)
  have b := q.read_pair h a
  unfold Objection at u
  rw [(h.read _ _ a).2,y] at u
  have d : Bond J K p j x := ⟨b.1.low,q.ranks.in_first mx,u.2.symm,u.1⟩
  exact ⟨d,d.on.symm.trans (b.1.on.trans b.2)⟩

theorem NearShort.listed (x : i ∈ Ioo l r) (z : j ∈ wings L l r R)
    (b : Bond J K p j i) (sg : Signed m k) (e : ordinate J K p i = k) :
    Distinguished J K p m k := by
  subst k
  by_contra n
  have w := z.elim (fun v => (q.weak _ x).1 _ v) (fun v => (q.weak _ x).2 _ v)
  apply w n b
  exact b.off_list q.sur.reg.multi n fun h =>
    (n ⟨sg,.inl (by subst m; exact signed_plane sg)⟩).elim

theorem NearShort.by_listed
    (each : ∀ k ∈ cutLevels J K p l r, Distinguished J K p m k → Nonquiet J K p t k →
      MiddleLevel J K p m L l r R k) : SignedMiddle J K p m L l r R := by
  apply q.by_nonquiet
  intro k mk sg u
  by_cases d : Distinguished J K p m k
  · exact each _ mk d u
  apply q.ranks.entire sg
  exact fun _ _ => ⟨fun _ => none,fun _ a _ z b e => (d (q.listed a z b sg e)).elim⟩

end
end Tame.Level
end

/-! ## Intrexagon.ReadsSide -/
section

/-!
# Transporting a missing sign through a sequence of motions
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a i j k x z : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q D : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}

def ReadsSide (J : Camera) (K : Knot) (p k : ℝ) (f : ℝ → Strip) (D : Set ℝ)
    (i : ℝ) (s : Bool) :=
  ¬ Facing (orients (!s) (level J K p k)) D i → Leans f k D i s

theorem Retains.reads (h : Retains M k) (v : front J K p i) :
    ReadsSide J K p k (M ∘ Chord.image J K p) D i s :=
  fun a => by simpa using h.negative v a

theorem ReadsSide.follow (u : ReadsSide J K p k f D i s) (a : Follows f g D i s) :
    ReadsSide J K p k g D i s := fun h => (u h).follows a

theorem ReadsSide.up (u : ReadsSide J K p k f D i s) (n : ¬ Minus (orients s (level J K p k)) i) :
    Leans f k D i s :=
  u fun h => n (by simpa only [orients_not,plus_neg] using h.plus)

theorem ReadsSide.down (u : ReadsSide J K p k f D i (!s)) (n : ¬ Plus (orients s (level J K p k)) i) :
    Leans f k D i (!s) :=
  u fun h => n (by simpa using h.plus)

theorem ReadsSide.both (u : ReadsSide J K p k f P i s)
    (v : ReadsSide J K p k f Q j (!s)) (z : ¬ Access J K p k s j i) :
    Leans f k P i s ∧ Leans f k Q j (!s) :=
  ⟨u.up (not_or.mp z).2,v.down (not_or.mp z).1⟩

theorem SelectSweep.read (e : SelectSweep m M f I P Q V k δ duty)
    (u : ReadsSide J K p k f D i s) (sub : D ⊆ I)
    (ok : ∀ᶠ x in 𝓝 i, x ∈ D → duty x ≠ some (!s)) :
    ReadsSide J K p k (M ∘ f) D i s := u.follow (e.follows sub ok)

theorem SelectSweep.dormant (e : SelectSweep m M f I P Q V k δ duty)
    (u : ReadsSide J K p k f D i s) (sub : D ⊆ I)
    (ok : ∀ᶠ x in 𝓝 i, x ∈ D → duty x = none) :
    ReadsSide J K p k (M ∘ f) D i s :=
  e.read u sub (ok.mono fun _ h a => by simp [h a])

theorem SelectSweep.protected (e : SelectSweep m M f I P Q V k δ duty)
    (u : ReadsSide J K p k f D i s) (sub : D ⊆ I) (ok : ∀ x ∈ D, duty x = none) :
    ReadsSide J K p k (M ∘ f) D i s := e.dormant u sub (Eventually.of_forall ok)

end
end Tame.Level
end

/-! ## Intrexagon.LastHinge -/
section

/-!
# The final simultaneous motion at the left cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}

structure LeftFinish (J : Camera) (K : Knot) (p k L l t r R : ℝ) (f : ℝ → Strip)
    (s : Bool) : Prop extends Current J K p k L l r R f where
  early : ∀ i j, MClash f k L l r R i j → i < t
  safe : ∀ i j, MClash f k L l r R i j →
    Leans f k (Ioo l r) i s ∧ Leans f k (wings L l r R) j (!s)
  inner : ReadsSide J K p k f (Ioo l r) l s
  outer : ReadsSide J K p k f (wings L l r R) l (!s)
  off : ∀ i j, MClash f k L l r R i j → proj J K p i ≠ proj J K p r

variable (q : NearShort J K p m L a l t r R)
include q

theorem LeftFinish.joint (u : LeftFinish J K p k L l t r R f s)
    (d : EarlyGuide J K p k L l t r R s) (x : MClash f k L l r R i j) :
    UpOK f k (Ioo l r) (wings L l r R) i s ∨ DownOK f k (Ioo l r) (wings L l r R) j s := by
  by_contra no
  obtain ⟨high,low⟩ := not_or.mp no
  unfold UpOK at high
  unfold DownOK at low
  push Not at high low
  obtain ⟨b,mb,c,n⟩ := high
  obtain ⟨d',md,v,z⟩ := low
  have nb : b ∉ wings L l r R := fun m => n (u.safe _ _ x).1
    (u.safe _ _ (x.otherLow c m)).2
  have nd : d' ∉ Ioo l r := fun m => z (u.safe _ _ (x.otherHigh v m)).1
    (u.safe _ _ x).2
  obtain ⟨w,y⟩ := q.read_low u.toCurrent x mb c
  have h := (q.read_high u.toCurrent x md v).1
  have lb : b = l := (outer_boundary mb nb).resolve_right (by
    intro a
    obtain rfl := mem_singleton_iff.mp a
    exact u.off i j x w.same.symm)
  have ld : d' = l := (middle_boundary md nd).resolve_right (by
    intro a
    obtain rfl := mem_singleton_iff.mp a
    exact u.off i j x ((q.read_pair u.toCurrent x).1.same.symm.trans h.same))
  subst b d'
  apply d.clear i ⟨x.first.1,u.early _ _ x⟩ j x.last w h (w.on.trans y)
  · have g : Facing (orients s (level J K p k)) (wings L l r R) l := by
      by_contra a
      exact n (u.safe _ _ x).1 (u.outer (by simpa using a))
    exact g.left ((gt_mem_nhds q.frame.gap : ∀ᶠ z in 𝓝 l, z < r).mono
      fun _ p b => (b.resolve_right (fun a => p.not_gt a.1)).2)
  have g : Facing (orients (!s) (level J K p k)) (Ioo l r) l := by
    by_contra a
    exact z (u.inner a) (u.safe _ _ x).2
  exact g.right (Eventually.of_forall fun _ v => v.1)

theorem LeftFinish.done (u : LeftFinish J K p k L l t r R f s)
    (d : EarlyGuide J K p k L l t r R s) (sg : Signed m k)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, Cleanup m M f (Icc L R) (Ioo l r) (wings L l r R) {k} (planes V) δ := by
  have h : Entire f (Ioo l r) (wings L l r R) k (threeDirections l r s (some s) s) := by
    intro i mi j mj b y
    have a := three_in (u := s) (w := some s) (v := s) mi
    have g : ∀ᶠ x in 𝓝 j, threeDirections l r s (some s) s x = some (!s) :=
      mj.elim (fun e => three_left e.2) (fun e => three_right q.frame.gap e.1)
    refine ⟨s,by simp [a.self_of_nhds],by simp [g.self_of_nhds],?_⟩
    exact (u.joint q d ⟨mi,mj,b,y⟩).imp (fun w => ⟨a,w.germ u.ranks mi y⟩)
      (fun w => ⟨g,w.germ u.ranks mj (b.on.trans y)⟩)
  exact h.move u.ranks sg c n pos

end
end Tame.Level
end

/-! ## Intrexagon.OpenLabels -/
section

/-!
# Extending a choice of two labels to open time intervals
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T S : Set ℝ}
variable {U : Set ℝ}

/-- A locally constant choice only on the specified set is sufficient.
At the other times the ambient assignment can be left undefined. -/
theorem component_labels {U : Bool → Set ℝ} (o : ∀ s, IsOpen (U s))
    (a : IsOpen D) (sub : S ⊆ D)
    (choose : ∀ T ⊆ S, IsPreconnected T → ∃ s, T ⊆ U s) :
    ∃ d : ℝ → Option Bool, (∀ x ∉ D, d x = none) ∧
      ∀ i ∈ S, ∃ s, i ∈ U s ∧ ∀ᶠ x in 𝓝 i, d x = some s := by
  classical
  have c (x) (_ : x ∈ S) :
      MapsTo id (connectedComponentIn S x) (U true) ∨
      MapsTo id (connectedComponentIn S x) (U false) := by
    obtain ⟨s,h⟩ := choose _ (connectedComponentIn_subset S x) isPreconnected_connectedComponentIn
    cases s
    · exact .inr h
    exact .inl h
  have e : IsEmbedding (S.domRestrict id) := IsEmbedding.subtypeVal
  obtain ⟨A,B,ca,cb,_,w⟩ := two_stops e isClosed_empty (fun _ _ => notMem_empty _) (o _) (o _) c
  have lip (T : Set ℝ) : Continuous (buffer T) :=
    (show LipschitzWith 1 (buffer T) from LipschitzWith.of_dist_le_mul
      fun a b => by simpa [Real.dist_eq] using buffer_lip T a b).continuous
  let d (x : ℝ) : Option Bool := if x ∈ D then
    if buffer B x < buffer A x then some true else some false else none
  refine ⟨d,fun _ n => ite_eq_right n,?_⟩
  intro i mi
  have y := a.mem_nhds (sub mi)
  rcases w _ mi with ⟨u,v,g⟩|⟨u,v,g⟩
  · have h : buffer B i < buffer A i :=
      (buffer_eq g).trans_lt (buffer_pos (by rwa [show closure A = A from ca.closure_eq]))
    refine ⟨true,u,?_⟩
    filter_upwards [y,((lip B).tendsto i).eventually_lt
      ((lip A).tendsto i) h] with x r b
    simp [d,r,b]
  have h : buffer A i < buffer B i :=
    (buffer_eq v).trans_lt (buffer_pos (by rwa [show closure B = B from cb.closure_eq]))
  refine ⟨false,u,?_⟩
  filter_upwards [y,((lip A).tendsto i).eventually_lt
    ((lip B).tendsto i) h] with x r b
  simp [d,r,b.not_gt]

def trouble (J : Camera) (K : Knot) (p k L l r : ℝ) (s : Bool) : Set Flow.Times :=
  {w ∈ Icc l r ×ˢ Icc L l | Bond J K p w.2 w.1 ∧ Access J K p k s w.2 w.1}

def cleanLeft (J : Camera) (K : Knot) (p k L l r : ℝ) (s : Bool) :=
  (Prod.fst '' closure (trouble J K p k L l r s))ᶜ

theorem cleanLeft_open (J K p k L l r s) : IsOpen (cleanLeft J K p k L l r s) := by
  have h : closure (trouble J K p k L l r s) ⊆ Icc l r ×ˢ Icc L l :=
    closure_minimal (fun _ a => a.1) (isClosed_Icc.prod isClosed_Icc)
  exact (((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure h).image
    continuous_fst).isClosed.isOpen_compl

theorem NearShort.clean (q : NearShort J K p m L a l t r R) (mi : i ∈ Ioo l r) :
    i ∈ cleanLeft J K p k L l r s ↔
      ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i := by
  constructor
  · intro u j mj b d
    exact u ⟨(i,j),subset_closure ⟨⟨Ioo_subset_Icc_self mi,mj⟩,b,d⟩,rfl⟩
  rintro h ⟨⟨i',j⟩,y,e⟩
  change i' = i at e
  subst i'
  have mj := (closure_minimal (show trouble J K p k L l r s ⊆ Icc l r ×ˢ Icc L l
    from fun _ h => h.1) (isClosed_Icc.prod isClosed_Icc) y).2
  have w := mem_closure_iff_frequently.mp y
  exact h _ mj (q.tgt.bond_closed q.arc.v mj.1 (mj.2.trans_lt mi.1)
    (mi.2.trans q.frame.right).le (w.mono fun _ z => z.2.1)) (far_closed (w.mono fun _ z => z.2.2))

end
end Tame.Level
end

/-! ## Intrexagon.LateDirection -/
section

/-!
# Choosing locally constant directions for the late marks
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {T S : Set ℝ}
variable {U : Set ℝ} {duty : ℝ → Option Bool}

def Seen (h : ℝ → ℝ) (s : Bool) (l r : ℝ) :=
  ∃ x ∈ Ioo l r, 0 < orients s h x

structure LateGuide (J : Camera) (K : Knot) (p k L l t r : ℝ)
    (d : ℝ → Option Bool) : Prop where
  off : ∀ i ∉ Ioo t r, d i = none
  good : ∀ i ∈ Ioo t r, ordinate J K p i = k →
    ∃ s, (∀ᶠ x in 𝓝 i, d x = some s) ∧ Seen (level J K p k) s l r ∧
      ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i

theorem LateGuide.middle (d : LateGuide J K p k L l t r duty) (lt : l < t)
    (mj : j ∈ wings L l r R) : duty j = none :=
  d.off _ (fun z => mj.elim (fun h => h.2.not_ge (lt.trans z.1).le) (fun h => z.2.not_gt h.1))

theorem LateGuide.early (d : LateGuide J K p k L l t r duty) (it : i < t) :
    ∀ᶠ x in 𝓝 i, duty x = none := by
  filter_upwards [Iio_mem_nhds it] with x h using d.off x (fun a => h.not_gt a.1)

theorem EarlyGuide.seen (u : EarlyGuide J K p k L l t r R s) : Seen (level J K p k) s l r := by
  obtain ⟨x,m,_⟩ := u.start.1
  exact u.start.2 _ ⟨m.1.trans m.2,le_rfl⟩ u.start.1

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.late_guide (sg : Signed m k) :
    ∃ d, LateGuide J K p k L l t r d := by
  classical
  let S := {i ∈ Ioo t r | ordinate J K p i = k}
  let U := fun s => cleanLeft J K p k L l r s ∩ {i : ℝ | Seen (level J K p k) s l r}
  have op (s) : IsOpen (U s) := (cleanLeft_open _ _ _ _ _ _ _ _).inter isOpen_const
  have earlier (i) (mi : i ∈ S) : i ∈ Ioo l r := ⟨q.lt.trans mi.1.1,mi.1.2⟩
  have ready (T : Set ℝ) (b : T ⊆ S) (c : IsPreconnected T) : ∃ s, T ⊆ U s := by
    obtain ⟨s,h,z⟩ := q.late c sg (fun _ e => (b e).1) (fun _ e => (b e).2)
      (fun _ e => q.gap q.lt (b e).1.1)
    refine ⟨s,?_⟩
    intro i mi
    obtain ⟨x,mx,v⟩ := (z i mi).occurs
    exact ⟨(q.clean (earlier _ (b mi))).mpr (h _ mi),x,⟨mx.1,mx.2.trans (b mi).1.2⟩,v⟩
  obtain ⟨d,n,z⟩ := component_labels (S := S) op (isOpen_Ioo (a := t) (b := r)) (fun _ e => e.1) ready
  refine ⟨d,n,?_⟩
  intro i mi y
  obtain ⟨s,⟨a,b⟩,u⟩ := z i ⟨mi,y⟩
  exact ⟨s,u,b,(q.clean (earlier i ⟨mi,y⟩)).mp a⟩

end
end Tame.Level
end

/-! ## Intrexagon.RightFirst -/
section

/-!
# A right exterior motion leaves the middle and left side unchanged
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {I : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}

def rightDuty (r : ℝ) (s : Bool) (x : ℝ) : Option Bool :=
  if r < x then some (!s) else none

theorem right_none (h : x ≤ r) : rightDuty r s x = none := ite_eq_right h.not_gt

theorem right_label (h : r < i) : ∀ᶠ x in 𝓝 i, rightDuty r s x = some (!s) := by
  filter_upwards [Ioi_mem_nhds h] with x h using ite_eq_left h

theorem right_unmoved (h : i < r) : ∀ᶠ x in 𝓝 i, rightDuty r s x = none := by
  filter_upwards [Iio_mem_nhds h] with x h using right_none h.le

theorem right_select (z : Ranks f I (Ioo l r) (wings L l r R))
    (b : ∀ i j, MClash f k L l r R i j → j ∈ Ioc r R →
      DownOK f k (Ioo l r) (wings L l r R) j s) :
    SelectPlan f (Ioo l r) (wings L l r R) k (fun _ j => r < j) (rightDuty r s) := by
  intro i mi j mj u e
  have c : MClash f k L l r R i j := ⟨mi,mj,u,e⟩
  have a : rightDuty r s i = none := right_none mi.2.le
  rcases mj with x|x
  · have h := x.2.trans (mi.1.trans mi.2)
    exact .inr ⟨h.not_gt,a,right_none h.le⟩
  have y := right_label (s := s) x.1
  exact .inl ⟨s,by simp [a],by simp [y.self_of_nhds],.inr ⟨y,(b _ _ c x).germ z c.last c.low⟩⟩

structure LeftOnly (J : Camera) (K : Knot) (p k L l r R : ℝ) (f : ℝ → Strip) : Prop
    extends Current J K p k L l r R f where
  left : ∀ i j, MClash f k L l r R i j → j ∈ Ico L l
  inner : ∀ i ∈ Icc l r, ∀ s, ReadsSide J K p k f (Ioo l r) i s
  outer : ∀ j ∈ Icc L l, ∀ s, ReadsSide J K p k f (wings L l r R) j s

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.right_first (sg : Signed m k) (u : Retains M k)
    (v : WingPlan J K p k l r (Ioc r R) s) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    let f := M ∘ Chord.image J K p
    ∃ N, Filtered m N f (Icc L R) (Ioo l r) (wings L l r R) V k δ (fun _ j => r < j) ∧
      LeftOnly J K p k L l r R (N ∘ f) ∧
      SelectSweep m N f (Icc L R) (Ioo l r) (wings L l r R) V k δ (rightDuty r s) := by
  intro f
  have h := q.frame.current q.tgt.live u
  have p0 : SelectPlan f (Ioo l r) (wings L l r R) k (fun _ j => r < j) (rightDuty r s) := by
    apply right_select h.ranks
    intro i j g y
    obtain ⟨b,e⟩ := q.read_pair h g
    exact (v _ g.first _ y b e).down u q.ranks g.last (b.on.trans e)
  obtain ⟨N,e,b⟩ := p0.move h.ranks sg c n pos
  refine ⟨N,b,⟨h.after q.frame b,?_,?_,?_⟩,e⟩
  · exact fun _ _ a => a.last.resolve_right fun y => a.kept b y.1
  · exact fun _ mi _ => e.protected (u.reads (q.tgt.live _ (q.frame.middle mi))) q.ranks.tk.first
      fun _ a => right_none a.2.le
  exact fun _ mj _ => e.dormant (u.reads (q.tgt.live _ (q.frame.exterior (.inl mj))))
    q.ranks.tk.last ((right_unmoved (mj.2.trans_lt q.frame.gap)).mono fun _ y _ => y)

end
end Tame.Level
end

/-! ## Intrexagon.LastLeft -/
section

/-!
# Separating late and early marks after the right comparison is clear
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}
variable (q : NearShort J K p m L a l t r R)
include q

theorem LeftOnly.high (z : LeftOnly J K p k L l r R f) (off : ordinate J K p r ≠ k)
    (x : MClash f k L l r R i j)
    (h : ∀ b ∈ Icc L l, Bond J K p b i → ¬ Access J K p k s b i) :
    UpOK f k (Ioo l r) (wings L l r R) i s := by
  intro b mb w
  obtain ⟨u,e⟩ := q.read_low z.toCurrent x mb w
  have bl : b ∈ Icc L l := by
    by_cases a : b ∈ wings L l r R
    · exact Ico_subset_Icc_self (z.left _ _ (x.otherLow w a))
    rcases outer_boundary mb a with h|h
    · subst b; exact right_mem_Icc.mpr q.frame.left.le
    obtain rfl := mem_singleton_iff.mp h
    exact (off (u.on.trans e)).elim
  exact (z.inner _ (Ioo_subset_Icc_self x.first) s).both (z.outer _ bl (!s)) (h _ bl u)

theorem LeftOnly.late (z : LeftOnly J K p k L l r R f) (off : ordinate J K p r ≠ k)
    (u : Nonquiet J K p t k) (d : LateGuide J K p k L l t r duty) :
    SelectPlan f (Ioo l r) (wings L l r R) k (fun i _ => t < i) duty := by
  intro i mi j mj b y
  have x : MClash f k L l r R i j := ⟨mi,mj,b,y⟩
  have a := d.middle q.lt mj
  obtain ⟨g,h⟩ := q.read_pair z.toCurrent x
  rcases (q.no_center u h (closed_wings (subset_closure mj)) g).lt_or_gt with ti|it
  · obtain ⟨s,r,_,v⟩ := d.good _ ⟨ti,mi.2⟩ h
    exact .inl ⟨s,by simp [r.self_of_nhds],by simp [a],
      .inl ⟨r,(z.high q off x v).germ z.ranks mi y⟩⟩
  exact .inr ⟨it.not_gt,(d.early it).self_of_nhds,a⟩

theorem LeftOnly.final (z : LeftOnly J K p k L l r R f) (off : ordinate J K p r ≠ k)
    (u : Nonquiet J K p t k) (d : LateGuide J K p k L l t r duty)
    (a0 : EarlyGuide J K p k L l t r R s)
    (e : SelectSweep m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ duty)
    (g : Filtered m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ (fun i _ => t < i)) :
    LeftFinish J K p k L l t r R (M ∘ f) s := by
  have early (i j) (x : MClash (M ∘ f) k L l r R i j) : i < t := by
    obtain ⟨f,y⟩ := q.read_pair z.toCurrent (x.old g)
    exact lt_of_le_of_ne (le_of_not_gt (x.kept g))
      (q.no_center u y (closed_wings (subset_closure x.last)) f).symm
  have inner (i) (mi : i ∈ Icc l r) (it : i < t) :=
    e.dormant (z.inner i mi s) q.ranks.tk.first ((d.early it).mono fun _ h _ => h)
  have outer (j) (mj : j ∈ Icc L l) :=
    e.protected (z.outer _ mj (!s)) q.ranks.tk.last (fun _ y => d.middle q.lt y)
  refine ⟨z.toCurrent.after q.frame g,early,?_,inner l (left_mem_Icc.mpr q.frame.gap.le) q.lt,
    outer l (right_mem_Icc.mpr q.frame.left.le),?_⟩
  · intro i j x
    have it := early i j x
    have mj := z.left _ _ (x.old g)
    obtain ⟨b,y⟩ := q.read_pair z.toCurrent (x.old g)
    exact (inner i (Ioo_subset_Icc_self x.first) it).both (outer j (Ico_subset_Icc_self mj))
      (a0.rule i ⟨x.first.1,it⟩ j mj b y)
  intro i j x h
  exact off ((congrArg Prod.snd h).symm.trans (q.read_pair z.toCurrent (x.old g)).2)

end
end Tame.Level
end

/-! ## Intrexagon.OffRight -/
section

/-!
# Every signed level except the right cut level
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i k x z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}
variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.empty_level (sg : Signed m k)
    (z : ¬ ∃ i ∈ Ioo l r, ordinate J K p i = k) :
    MiddleLevel J K p m L l r R k := by
  apply q.ranks.entire sg
  exact fun _ _ => ⟨fun _ => none,fun i a _ _ _ e => (z ⟨i,a,e⟩).elim⟩

theorem NearShort.off_right (d : Distinguished J K p m k) (u : Nonquiet J K p t k)
    (off : ordinate J K p r ≠ k) : MiddleLevel J K p m L l r R k := by
  by_cases hit : ∃ i ∈ Ioo l r, ordinate J K p i = k
  case neg => exact q.empty_level d.1 hit
  obtain ⟨i,mi,h⟩ := hit
  obtain ⟨s,_,v⟩ := q.right_free mi h d off
  obtain ⟨α,g⟩ := q.guide d
  obtain ⟨duty,late⟩ := q.late_guide d.1
  intro M w V c n δ pos
  obtain ⟨N,a,z,_⟩ := q.right_first d.1 w (s := s) v c n (half_pos pos)
  have t0 := half_pos (half_pos pos)
  obtain ⟨B,b,x⟩ := (z.late q off u late).move z.ranks d.1 c n t0
  obtain ⟨H,r⟩ := (z.final q off u late g b x).done q g d.1 c n t0
  exact ⟨N.trans (B.trans H),a.then_finish (x.then_finish r)⟩

theorem NearShort.except_right
    (h : Distinguished J K p m (ordinate J K p r) → Nonquiet J K p t (ordinate J K p r) →
      MiddleLevel J K p m L l r R (ordinate J K p r)) :
    SignedMiddle J K p m L l r R := by
  apply q.by_listed
  intro k _ d u
  by_cases off : ordinate J K p r = k
  · subst k
    exact h d u
  exact q.off_right d u off

end
end Tame.Level
end

/-! ## Intrexagon.AfterLevels -/
section

/-!
# Two remaining motion assertions for the short and upper cuts
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a d x z L l r R : ℝ} {m : Mode} {g : ℝ → Strip} {v : Z}
variable {h : ℝ → ℝ}

def RightCutLevel : Prop :=
  ∀ {J K p m L a l t r R}, NearShort J K p m L a l t r R →
    Distinguished J K p m (ordinate J K p r) → Nonquiet J K p t (ordinate J K p r) →
    MiddleLevel J K p m L l r R (ordinate J K p r)

def FinishShort : Prop :=
  ∀ {J K p L a l t r R}, NearShort J K p .plane L a l t r R →
    MoveData J K p t .plane → (ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) →
    SignedMiddle J K p .plane L l r R → Inward J K p L l t r R

theorem NearShort.finish (q : NearShort J K p m L a l t r R) (v : MoveData J K p t m)
    (sign : RightCutLevel) (other : FinishShort) : Inward J K p L l t r R := by
  have sg := q.except_right (sign q)
  by_cases o : m = .plane ∧ (ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0)
  · obtain ⟨rfl,h⟩ := o
    exact other q v h sg
  apply q.inward v sg
  intro e
  have n : ¬ (ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) := fun h => o ⟨e,h⟩
  rw [not_or,not_not,not_not] at n
  exact FinishMiddle.on_line n.1 n.2 e

theorem after_levels (sign : RightCutLevel) (other : FinishShort) : ThreeCases := by
  apply after_cover
  · intro J K p t m L l r R a d v z ll rr g x
    exact (g.near v z ll rr x).finish v sign other
  intro J K p t m L l r R a v z ll lt rr g
  exact (g.near v z ll lt rr).finish v sign other

end
end Tame.Level
end

/-! ## Intrexagon.AtRight -/
section

/-!
# The distinguished level through the forward guard
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T S : Set ℝ}
variable {U : Set ℝ} {duty : ℝ → Option Bool}

structure AtRight (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (k L a l t r R : ℝ) : Prop
    extends NearShort J K p m L a l t r R where
  eq : ordinate J K p r = k
  dist : Distinguished J K p m k
  nq : Nonquiet J K p t k

def ReadyLate (J : Camera) (K : Knot) (p k L l : ℝ) (s : Bool) (i : ℝ) :=
  Seen (level J K p k) s l i ∧
    ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i

structure LateLabels (J : Camera) (K : Knot) (p k L l t r : ℝ)
    (d : ℝ → Option Bool) : Prop where
  off : ∀ i ∉ Ioo t r, d i = none
  marked : ∀ i ∈ Ioo t r, ordinate J K p i = k →
    ∃ s, (∀ᶠ x in 𝓝 i, d x = some s) ∧ ReadyLate J K p k L l s i

theorem Seen.widen (z : Seen h s i j) (a : l ≤ i) (b : j ≤ r) : Seen h s l r := by
  obtain ⟨x,m,q⟩ := z
  exact ⟨x,Ioo_subset_Ioo a b m,q⟩

theorem seen_open (h : ℝ → ℝ) (s l) : IsOpen {i | Seen h s l i} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro i ⟨x,⟨lx,xi⟩,z⟩
  filter_upwards [Ioi_mem_nhds xi] with j v using ⟨x,⟨lx,v⟩,z⟩

theorem LateLabels.get (v : LateLabels J K p k L l t r duty) (mi : i ∈ Ioo t r)
    (y : ordinate J K p i = k) (e : duty i = some s) :
    (∀ᶠ x in 𝓝 i, duty x = some s) ∧ ReadyLate J K p k L l s i := by
  obtain ⟨b,h,n⟩ := v.marked _ mi y
  obtain rfl := Option.some.inj (h.self_of_nhds.symm.trans e)
  exact ⟨h,n⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.labels : ∃ d, LateLabels J K p k L l t r d := by
  let S := {i ∈ Ioo t r | ordinate J K p i = k}
  let U := fun s => cleanLeft J K p k L l r s ∩ {i | Seen (level J K p k) s l i}
  have op (s) : IsOpen (U s) := (cleanLeft_open _ _ _ _ _ _ _ _).inter (seen_open _ _ _)
  have earlier (i) (mi : i ∈ S) : i ∈ Ioo l r := ⟨q.lt.trans mi.1.1,mi.1.2⟩
  have ready (T : Set ℝ) (b : T ⊆ S) (c : IsPreconnected T) : ∃ s, T ⊆ U s := by
    obtain ⟨s,h,z⟩ := q.late c q.dist.1 (fun _ e => (b e).1) (fun _ e => (b e).2)
      (fun _ e => q.gap q.lt (b e).1.1)
    exact ⟨s,fun i mi => ⟨(q.clean (earlier _ (b mi))).mpr (h _ mi),(z _ mi).occurs⟩⟩
  obtain ⟨d,n,z⟩ := component_labels (S := S) op isOpen_Ioo (fun _ e => e.1) ready
  refine ⟨d,n,?_⟩
  intro i mi y
  obtain ⟨s,⟨a,b⟩,u⟩ := z i ⟨mi,y⟩
  exact ⟨s,u,b,(q.clean (earlier i ⟨mi,y⟩)).mp a⟩

theorem AtRight.chosen : ∃ w, Chosen (layer J k) K p w :=
  q.dist.chosen q.sur.reg q.sur.levels.1
    ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans (q.frame.left.trans q.frame.gap),
      q.frame.right.trans q.tgt.rp⟩ q.active.bond.high q.eq

end
end Tame.Level
end

/-! ## Intrexagon.AssignedSign -/
section

/-!
# An assigned direction that encounters an obstruction must already have occurred
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

def Assigned (t : ℝ) (α : Bool) (d : ℝ → Option Bool) (i : ℝ) (s : Bool) :=
  (i < t ∧ s = α) ∨ (t < i ∧ d i = some s)

structure Labels (J : Camera) (K : Knot) (p k L l t r R : ℝ)
    (α : Bool) (d : ℝ → Option Bool) : Prop where
  early : EarlyGuide J K p k L l t r R α
  late : LateLabels J K p k L l t r d

theorem Assigned.unique (u : Assigned t α duty i s) (v : Assigned t α duty i θ) : s = θ := by
  rcases u with ⟨a,rfl⟩|⟨a,e⟩ <;> rcases v with ⟨b,rfl⟩|⟨b,g⟩
  · rfl
  · exact (a.not_gt b).elim
  · exact (a.not_gt b).elim
  exact Option.some.inj (e.symm.trans g)

theorem Labels.seen (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k)
    (a : Assigned t α duty i s) : Seen (level J K p k) s l r := by
  rcases a with ⟨_,rfl⟩|⟨h,y⟩
  · exact v.early.seen
  exact (v.late.get ⟨h,mi.2⟩ e y).2.1.widen le_rfl mi.2.le

theorem continue_initial (u : Initial h l r) (li : l < i)
    (eq : h i = 0) (z : ¬ ∃ x ∈ Ioo l i, 0 < h x)
    (gap : NonflatGap h i r) : Initial h i r := by
  refine ⟨gap,?_⟩
  rintro a ⟨ia,ar⟩ ⟨b,⟨ib,ba⟩,n⟩
  obtain ⟨x,⟨lx,xa⟩,p⟩ := u.2 a ⟨li.trans ia,ar⟩ ⟨b,⟨li.trans ib,ba⟩,n⟩
  have ix : i < x := by
    rcases lt_trichotomy i x with g|rfl|g
    · exact g
    · exact (p.ne' eq).elim
    exact (z ⟨x,⟨lx,g⟩,p⟩).elim
  exact ⟨x,⟨ix,xa⟩,p⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.before_hit (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (mj : j ∈ Icc r R) (b : Bond J K p j i)
    (e : ordinate J K p i = k) (a0 : Assigned t α duty i s) (z : Access J K p k s j i) :
    Seen (level J K p k) s l i := by
  rcases a0 with ⟨it,rfl⟩|⟨ti,h⟩
  · by_contra n
    have zero := (orients_zero s (level J K p k) i).mpr (b.high.level_iff.mpr e)
    obtain ⟨x,mx,nx⟩ := q.gap (k := k) it q.tr
    have init := continue_initial v.early.start mi.1 zero n
      ⟨x,mx,mt (orients_zero _ _ _).mp nx⟩
    exact q.noB _ ⟨mi.1.le,it⟩ _ mj (force_back init mj.1 q.dist.1 b e z)
  exact (v.late.get ⟨ti,mi.2⟩ e h).2.1

end
end Tame.Level
end

/-! ## Intrexagon.SignTail -/
section

/-!
# A departure at the last mark rules out a sign throughout the tail
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}
variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.second_test (lj : L ≤ j) (ji : j < i) (ih : i < x) (hy : x < y) (yr : y ≤ R)
    (v : Bond J K p j x) (b : Bond J K p y i) (ei : ordinate J K p i = k)
    (eh : ordinate J K p x = k) (w : Seen (level J K p k) s j i) :
    ¬ Available₂ (orients s (level J K p k)) j i x y := by
  have o : Ordered j i x y p := ⟨ji,ih,hy,yr.trans_lt q.tgt.rp,
    q.tgt.pl.trans_le (by gcongr)⟩
  obtain ⟨u,mu,z⟩ := w
  obtain ⟨_,ch⟩ := q.chosen
  intro a0
  have success : Success (orients s (level J K p k)) j i x y :=
    ⟨u,z,.inr (.inl ⟨mu.1,mu.2,a0⟩)⟩
  apply q.sur.absent
  apply ch.rules _ _ _ _ (b.link v o ei eh)
  cases s
  · exact .inr success
  exact .inl success

theorem AtRight.last_departure (mi : i ∈ Ioo l r) (my : y ∈ Ioc r R)
    (b : Bond J K p y i) (e : ordinate J K p i = k)
    (w : Seen (level J K p k) θ l i) (av : Access J K p k (!θ) a r)
    (z : Access J K p k θ y i) : Plus (orients θ (level J K p k)) y := by
  apply Or.resolve_right z
  intro v
  apply q.second_test q.la (q.al.trans_lt mi.1) mi.2 my.1 my.2 q.active.bond b e q.eq
    (w.widen q.al le_rfl)
  right
  refine ⟨v,?_⟩
  simpa only [Access,Far,orients_not,plus_neg,minus_neg] using av

theorem AtRight.suffix (mi : i ∈ Ioo l r) (my : y ∈ Icc r R)
    (b : Bond J K p y i) (e : ordinate J K p i = k)
    (w : Seen (level J K p k) θ l i) (z : Plus (orients θ (level J K p k)) y)
    (mx : x ∈ Ioo i r) (ex : ordinate J K p x = k) :
    ReadyLate J K p k L l θ x := by
  refine ⟨w.widen le_rfl mx.1.le,?_⟩
  intro j mj h a0
  exact q.second_test mj.1 (mj.2.trans_lt mi.1) mx.1 (mx.2.trans_le my.1) my.2 h b e ex
    (w.widen mj.2 le_rfl) (Or.inl ⟨z,a0⟩)

theorem AtRight.change (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (my : y ∈ Icc r R) (b : Bond J K p y i)
    (e : ordinate J K p i = k) (u : Assigned t α duty i θ)
    (z : Plus (orients θ (level J K p k)) y) :
    ∃ d, Labels J K p k L l t r R α d ∧
      (∀ᶠ x in 𝓝 r, x < r → d x = some θ) ∧
      ∀ x s, Assigned t α d x s → Assigned t α duty x s ∨ (t < x ∧ s = θ) := by
  have w := q.before_hit v mi my b e u (.inl z)
  let d (x : ℝ) := if x ∈ Ioo (max t i) r then some θ else duty x
  have same (x) (n : x ∉ Ioo t r) : d x = none := by
    have h : x ∉ Ioo (max t i) r := fun y => n ⟨(le_max_left _ _).trans_lt y.1,y.2⟩
    rw [show d x = duty x from ite_eq_right h,v.late.off x n]
  have finalPart : ∀ᶠ x in 𝓝 r, x < r → d x = some θ := by
    filter_upwards [Ioi_mem_nhds (max_lt q.tr mi.2)] with x a0 h
    exact ite_eq_left (show x ∈ Ioo (max t i) r from ⟨a0,h⟩)
  refine ⟨d,⟨v.early,⟨same,?_⟩⟩,finalPart,?_⟩
  · intro x m h
    rcases lt_trichotomy i x with a0|rfl|a0
    · have hx := max_lt m.1 a0
      refine ⟨θ,?_,q.suffix mi my b e w z ⟨a0,m.2⟩ h⟩
      filter_upwards [Ioo_mem_nhds hx m.2] with a ma using ite_eq_left ma
    · have l0 := (u.resolve_left fun a => m.1.not_gt a.1).2
      obtain ⟨p0,r0⟩ := v.late.get m h l0
      refine ⟨θ,?_,r0⟩
      filter_upwards [p0] with a ha
      simp [d,ha]
    obtain ⟨s,g,r0⟩ := v.late.marked _ m h
    refine ⟨s,?_,r0⟩
    filter_upwards [g,Iio_mem_nhds a0] with a ha n
    have f : a ∉ Ioo (max t i) r := fun m => n.not_gt ((le_max_right _ _).trans_lt m.1)
    exact (ite_eq_right f).trans ha
  rintro x s (a0|⟨h,z⟩)
  · exact .inl (.inl a0)
  by_cases m : x ∈ Ioo (max t i) r
  · exact .inr ⟨h,Option.some.inj (z.symm.trans (ite_eq_left m))⟩
  exact .inl (.inr ⟨h,(show d x = duty x from ite_eq_right m).symm.trans z⟩)

end
end Tame.Level
end

end
