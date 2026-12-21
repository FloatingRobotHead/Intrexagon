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
public import Intrexagon.LocalGeometry.Part04

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.BandAssembly -/
section

/-!
# Simultaneous repair by disjoint small motions
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

structure BandMove (f : ℝ → Strip) (b : ℝ) (P Q : Set ℝ) (F S : Set Strip)
    (δ : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  small : Stack.Small M δ
  fixed : EqOn M id F
  support : ∀ x ∉ S, M x = x
  stop : ∀ x : Strip, δ ≤ dist x.2 (f b).2 → M x = x
  other : EqOn (M ∘ f) f (insert b Q)
  order : ∀ i ∈ P, f i ∈ S → ∀ j ∈ insert b Q,
    (M (f i)).2 = (f j).2 → (M (f i)).1 ≤ (f j).1

structure Slice (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (F : Set Strip)
    (l r : ℝ) : Prop where
  lower : (f b).1 < l
  width : l < r
  left : MissHeight f (Icc A C) (f b).2 l
  right : MissHeight f (Icc A C) (f b).2 r
  safe : ∀ x : Strip, x ∈ band l r → x ∉ F
  high : ∀ j ∈ Q, (f j).2 = (f b).2 → r < (f j).1

def BandMoves : Prop :=
  ∀ {f A b C P Q F l r}, Site f A b C P Q F → WholeBefore f P Q →
    Slice f A b C P Q F l r → ∀ δ > 0, ∃ M, BandMove f b P Q F (band l r) δ M

variable {A b C e i j z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {M : Strip ≃ₜ Strip}

theorem Ladder.slice (d : Ladder f (Icc A C) b z) (k : Ceiling f A b C P Q F z) (n : ℕ) :
    Slice f A b C P Q F (d.level (n+1)) (d.level n) :=
  ⟨d.above _,d.anti (Nat.lt_succ_self _),d.free _,d.free _,
    fun x a => k.safe x ((d.above _).trans a.1).le (a.2.le.trans (d.cap _)),
    fun _ m eq => (d.cap n).trans_lt (k.above _ m eq)⟩

theorem assemble (moves : BandMoves) : UpperRepair := by
  intro f A b C P Q F h ord hit δ pos
  obtain ⟨z,k⟩ := ceiling h ord hit
  obtain ⟨d⟩ := ladder h k
  choose G g using fun n => moves h ord (d.slice k n) _
    (lt_min pos (sub_pos.mpr (d.above n)))
  have sep : Separate d.bands G := by
    refine ⟨d.disjoint,fun n => (g n).support,?_⟩
    intro ε pe
    filter_upwards [d.limit.eventually (gt_mem_nhds (lt_add_of_pos_left (f b).1 pe))] with n m
    exact fun x => ((g n).small x).trans ((min_le_right _ _).trans_lt (sub_lt_iff_lt_add.mpr m))
  obtain ⟨M,a,on,off⟩ := sep.assemble fun n => (g n).approx
  have same (j) (mj : j ∈ insert b Q) : M (f j) = f j := by
    by_cases z : ∃ n, f j ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      exact (on n _ m).trans ((g n).other mj)
    exact off _ (not_exists.mp z)
  refine ⟨M,a,?_,?_,?_,?_⟩
  · intro x
    by_cases z : ∃ n, x ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      rw [on n _ m]
      exact ((g n).small x).trans_le (min_le_left _ _)
    rw [off _ (not_exists.mp z),dist_self]
    exact pos
  · intro x hx
    by_cases z : ∃ n, x ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      exact (on n _ m).trans ((g n).fixed hx)
    exact off _ (not_exists.mp z)
  · intro x hx
    by_cases z : ∃ n, x ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      exact (on n _ m).trans ((g n).stop x ((min_le_left _ _).trans hx))
    exact off _ (not_exists.mp z)
  intro i mi j mj eq
  simp only [Function.comp_apply,same j mj] at eq ⊢
  rcases mi with rfl|mi
  · rw [same _ (mem_insert _ _)] at eq ⊢
    rcases mj with rfl|mj
    · exact le_rfl
    exact (k.high.trans (k.above _ mj eq.symm)).le
  by_cases e : ∃ n, f i ∈ d.bands n
  · obtain ⟨n,m⟩ := e
    rw [on n _ m] at eq ⊢
    exact (g n).order i mi m j mj eq
  rw [off _ (not_exists.mp e)] at eq ⊢
  rcases mj with rfl|mj
  · exact le_of_not_gt fun lt => e (d.cover (h.tk.first mi) eq lt (k.below _ mi eq))
  exact ord _ mi _ mj eq

theorem repair (moves : BandMoves) : TipRepair := reduce (assemble moves)

end
end Tame.Tip
end

/-! ## Intrexagon.TraceWindow -/
section

/-!
# Localization on compact parameter intervals
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem localize {α : Type*} [MetricSpace α] {v : α} {g : ℝ → α} {p : ℝ → Prop}
    (k : IsCompact D) (c : ContinuousOn g D)
    (h : ∀ i ∈ D, g i = v → ∀ᶠ j in 𝓝[D] i, p j) :
    ∃ ρ > 0, ∀ i ∈ D, dist (g i) v < ρ → p i := by
  let U := interior {i | i ∈ D → p i}
  have ck := (k.diff isOpen_interior).image_of_continuousOn
    (c.mono (sdiff_subset : D \ U ⊆ D))
  have out : v ∉ g '' (D \ U) := by
    rintro ⟨i,⟨mi,n⟩,e⟩
    exact n (mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (h i mi e)))
  obtain ⟨ρ,pos,m⟩ := Metric.mem_nhds_iff.mp (ck.isClosed.isOpen_compl.mem_nhds out)
  refine ⟨ρ,pos,fun i mi d => ?_⟩
  have a : i ∈ U := by
    by_contra n
    exact m (show g i ∈ ball v ρ from d) ⟨i,⟨mi,n⟩,rfl⟩
  exact interior_subset a mi

theorem window {a c : ℝ} (ac : a < c) (mi : i ∈ Icc a c) {p : ℝ → Prop}
    (h : ∀ᶠ j in 𝓝[Icc a c] i, p j) :
    ∃ s t, s < t ∧ Icc s t ⊆ Icc a c ∧ Icc s t ∈ 𝓝[Icc a c] i ∧ ∀ j ∈ Icc s t, p j := by
  obtain ⟨d,pos,m⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let r := d/2
  have hr := half_pos pos
  have dr := half_lt_self pos
  let s := max a (i-r)
  let t := min c (i+r)
  have w : Icc s t ⊆ Icc a c := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  refine ⟨s,t,max_lt (lt_min ac (mi.1.trans_lt (lt_add_of_pos_right _ hr)))
    (lt_min ((sub_lt_self _ hr).trans_le mi.2)
      ((sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr))),w,?_,?_⟩
  · have a := Icc_mem_nhds (sub_lt_self i hr) (lt_add_of_pos_right i hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds a,self_mem_nhdsWithin] with x m n
    exact ⟨max_le n.1 m.1,le_min n.2 m.2⟩
  intro j mj
  have h1 := (max_le_iff.mp mj.1).2
  have h2 := (le_min_iff.mp mj.2).2
  have e : j ∈ ball i d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    unfold r at h1 h2
    constructor <;> linarith
  exact m e (w mj)

theorem separates {s t : ℝ} (h : Thin f D u) (w : s < t) (sub : Icc s t ⊆ D) :
    ∃ i ∈ Icc s t, (f i).2 ≠ u := by
  by_contra! all
  have a := left_mem_Icc.mpr w.le
  have b := right_mem_Icc.mpr w.le
  obtain ⟨k,m,z⟩ := h s (sub a) t (sub b) w (all s a) (all t b)
  exact z (all k (Ioo_subset_Icc_self m))

theorem intervals (h : HalfFrame f A b C e P Q F) :
    (∃ a c, a < c ∧ insert b P = Icc a c ∧ (a = b ∨ c = b)) ∧
    (∃ a c, a < c ∧ insert b Q = Icc a c ∧ (a = b ∨ c = b)) := by
  rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩
  · exact ⟨⟨A,b,h.cut.1,a,Or.inr rfl⟩,⟨b,C,h.cut.2,c,Or.inl rfl⟩⟩
  exact ⟨⟨b,C,h.cut.2,a,Or.inl rfl⟩,⟨A,b,h.cut.1,c,Or.inr rfl⟩⟩

end
end Tame.Tip
end

/-! ## Intrexagon.BandTrace -/
section

/-!
# The low intervals in a single band form a continuum near the cut projection
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def shadow (f : ℝ → Strip) (D : Set ℝ) := (fun i => (f i).2) '' D

def portion (f : ℝ → Strip) (D : Set ℝ) (l r : ℝ) :=
  {i ∈ D | (f i).1 ∈ Icc l r}

structure LowTrace (f : ℝ → Strip) (P : Set ℝ) (b l r : ℝ) (E : Set Z) : Prop where
  comp : IsCompact E
  conn : IsPreconnected E
  hit : (f b).2 ∈ E
  other : ∃ v ∈ E, v ≠ (f b).2
  inside : E ⊆ shadow f (portion f (insert b P) l r)
  near : ∃ ρ > 0, ∀ i ∈ portion f (insert b P) l r, dist (f i).2 (f b).2 < ρ → (f i).2 ∈ E

variable {A b C e i j l r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip}

theorem compact_portion (k : IsCompact D) (c : ContinuousOn f D) (l r : ℝ) :
    IsCompact (portion f D l r) :=
  k.of_isClosed_subset (c.fst.preimage_isClosed_of_isClosed k.isClosed isClosed_Icc)
    (fun _ a => a.1)

theorem Windows.window {p : ℝ → Prop} (w : Windows f D b) (mi : i ∈ D)
    (e : (f i).2 = (f b).2) (g : ∀ᶠ j in 𝓝[D] i, p j) :
    ∃ x z, x < z ∧ Icc x z ⊆ D ∧ Icc x z ∈ 𝓝[D] i ∧
      (i = b → x = b ∨ z = b) ∧ ∀ j ∈ Icc x z, p j := by
  obtain ⟨a,c,ac,sub,n,d⟩ := w i mi e
  have m := mem_of_mem_nhdsWithin mi n
  obtain ⟨x,z,l,s,r,t⟩ := Tip.window ac m (g.filter_mono (nhdsWithin_mono _ sub))
  refine ⟨x,z,l,s.trans sub,nhdsWithin_le_of_mem n r,?_,t⟩
  intro eq
  have v := mem_of_mem_nhdsWithin m r
  rcases d eq with h|h
  · exact Or.inl (le_antisymm (v.1.trans_eq eq) (h ▸ (s (left_mem_Icc.mpr l.le)).1))
  exact Or.inr (le_antisymm ((s (right_mem_Icc.mpr l.le)).2.trans_eq h) (eq ▸ v.2))

theorem full_window (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r)
    (mi : i ∈ portion f (insert b P) l r) (y : (f i).2 = (f b).2) :
    ∃ x z, x < z ∧ Icc x z ⊆ portion f (insert b P) l r ∧
      Icc x z ∈ 𝓝[portion f (insert b P) l r] i := by
  have sub := h.sub.1
  have ii := sub mi.1
  have in0 : (f i).1 ∈ Ioo l r :=
    ⟨mi.2.1.lt_of_ne (s.left i ii y).symm,mi.2.2.lt_of_ne (s.right i ii y)⟩
  have local0 := (h.tk.cont.fst.mono sub i mi.1).eventually (Ioo_mem_nhds in0.1 in0.2)
  obtain ⟨v,w,lt,g,m,_,e⟩ := h.windows.1.window mi.1 y local0
  exact ⟨v,w,lt,fun j t => ⟨g t,Ioo_subset_Icc_self (e j t)⟩,
    nhdsWithin_mono i (show portion f (insert b P) l r ⊆ insert b P from fun _ y => y.1) m⟩

theorem trace_low (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r)
    (hit : (f b).2 ∈ shadow f (portion f (insert b P) l r)) :
    ∃ E, LowTrace f P b l r E := by
  let D := portion f (insert b P) l r
  let B := shadow f D
  let E := closure (connectedComponentIn B (f b).2)
  obtain ⟨k,m⟩ := And.intro h.compact.1 h.sub.1
  have kd : IsCompact D := compact_portion k (h.tk.cont.mono m) _ _
  have sub : D ⊆ Icc A C := fun _ a => m a.1
  have c := h.tk.cont.snd.mono sub
  have cb : IsCompact B := kd.image_of_continuousOn c
  have inc : E ⊆ B := closure_minimal (connectedComponentIn_subset _ _) cb.isClosed
  have localE (i) (mi : i ∈ D) (y : (f i).2 = (f b).2) :
      ∃ x z, x < z ∧ Icc x z ⊆ D ∧ Icc x z ∈ 𝓝[D] i ∧ shadow f (Icc x z) ⊆ E := by
    obtain ⟨x,z,lt,sub,t⟩ := full_window h s mi y
    refine ⟨x,z,lt,sub,t,Subset.trans ?_ subset_closure⟩
    have w := isPreconnected_Icc.image _ (c.mono sub)
    exact w.subset_connectedComponentIn ⟨i,mem_of_mem_nhdsWithin mi t,y⟩ (image_mono sub)
  refine ⟨E,cb.of_isClosed_subset isClosed_closure inc,
    isPreconnected_connectedComponentIn.closure,subset_closure (mem_connectedComponentIn hit),
    ?_,inc,?_⟩
  · obtain ⟨i,mi,eq⟩ := hit
    obtain ⟨x,z,lt,d,_,w⟩ := localE i mi eq
    obtain ⟨j,mj,n⟩ := separates (h.thin (f b).2) lt (d.trans sub)
    exact ⟨_,w ⟨_,mj,rfl⟩,n⟩
  refine localize (p := fun i => (f i).2 ∈ E) kd c ?_
  intro i mi y
  obtain ⟨x,z,_,_,t,w⟩ := localE i mi y
  exact (eventually_mem_set.mpr t).mono fun j mj => w ⟨j,mj,rfl⟩

end
end Tame.Tip
end

/-! ## Intrexagon.CutDisk -/
section

/-!
# Restricting the two ranks to a disk about one cut
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {u : Z}
variable {d ρ : ℝ}

def trim (f : ℝ → Strip) (P : Set ℝ) (u : Z) (ρ : ℝ) :=
  {i ∈ P | dist (f i).2 u ≤ ρ}

theorem trim_sub : trim f P u ρ ⊆ P := fun _ m => m.1

theorem compact_trim (k : IsCompact P) (c : ContinuousOn f P) (u : Z) (ρ : ℝ) :
    IsCompact (trim f P u ρ) :=
  k.of_isClosed_subset (c.snd.preimage_isClosed_of_isClosed k.isClosed
    (isClosed_closedBall (x := u) (ε := ρ))) trim_sub

theorem Windows.trimmed (w : Windows f P b) (c : ContinuousOn f P) (p : 0 < ρ) :
    Windows f (trim f P (f b).2 ρ) b := by
  intro i mi e
  have near : ball (f b).2 ρ ∈ 𝓝 (f i).2 := by rw [e]; exact ball_mem_nhds _ p
  have t : ∀ᶠ j in 𝓝[P] i, dist (f j).2 (f b).2 ≤ ρ :=
    ((c.snd i mi.1).eventually near).mono fun _ m => (mem_ball.mp m).le
  obtain ⟨x,y,l,s,n,h,k⟩ := w.window mi.1 e t
  exact ⟨x,y,l,fun j m => ⟨s m,k j m⟩,nhdsWithin_mono _ trim_sub n,h⟩

def Omit (P : Set ℝ) (b d : ℝ) := {i ∈ P | i ≠ b ∧ i ≠ d}

structure Junction (f : ℝ → Strip) (A C : ℝ) (P Q : Set ℝ) (b d : ℝ) : Prop where
  cut : b ∈ Ioo A C
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  cp : IsCompact P
  cq : IsCompact Q
  both : b ∈ P ∩ Q
  windows : Windows f P b ∧ Windows f Q b
  meet : ∀ i ∈ P, i ∈ Q → i = b ∨ i = d
  cover : Icc A C ⊆ P ∪ Q
  ord : WholeBefore f (Omit P b d) (Omit Q b d)

theorem Junction.restrict (h : Junction f A C P Q b d)
    (p : 0 < ρ) (s : ρ < dist (f d).2 (f b).2) :
    ∃ U V, Site f A b C U V ∅ ∧ WholeBefore f U V ∧
      insert b U = trim f P (f b).2 ρ ∧ insert b V = trim f Q (f b).2 ρ := by
  let T (D : Set ℝ) := trim f D (f b).2 ρ
  let U (D : Set ℝ) := T D \ {b}
  have ex (D : Set ℝ) : U D ⊆ Omit D b d := by
    intro i m
    exact ⟨m.1.1,m.2,fun e => s.not_ge (e ▸ m.1.2)⟩
  have eq (D : Set ℝ) (e : b ∈ D) : insert b (U D) = T D := by
    have y : b ∈ T D := ⟨e,(dist_self _).le.trans p.le⟩
    ext i
    simp only [U,mem_insert_iff,Set.mem_sdiff,mem_singleton_iff]
    grind
  have usub (D : Set ℝ) : U D ⊆ D := fun _ m => m.1.1
  have cp := h.tk.cont.mono h.tk.first
  have cq := h.tk.cont.mono h.tk.last
  have up := eq P h.both.1
  have uq := eq Q h.both.2
  refine ⟨U P,U Q,⟨h.cut,⟨h.tk.comp,h.tk.cont,h.tk.inj,(usub P).trans h.tk.first,
    (usub Q).trans h.tk.last⟩,h.thin,isClosed_empty,fun _ _ _ _ _ _ _ m => m.elim,
    notMem_empty _,⟨fun _ _ m => m.elim,fun _ _ m => m.elim⟩,?_,?_,?_,?_⟩,
    fun _ m _ n => h.ord _ (ex _ m) _ (ex _ n),up,uq⟩
  · rw [up,uq]
    exact ⟨compact_trim h.cp cp _ _,compact_trim h.cq cq _ _⟩
  · rw [up,uq]
    exact ⟨h.windows.1.trimmed cp p,h.windows.2.trimmed cq p⟩
  · refine disjoint_left.mpr fun i m n => ?_
    exact (h.meet _ (usub _ m) (usub _ n)).elim (ex _ m).2.1 (ex _ m).2.2
  intro i mi e
  rw [up,uq]
  have z : dist (f i).2 (f b).2 ≤ ρ := by rw [e,dist_self]; exact p.le
  exact (h.cover mi).imp (fun y => ⟨y,z⟩) (fun y => ⟨y,z⟩)

end
end Tame.Tip
end

/-! ## Intrexagon.ShortTip -/
section

/-!
# The opposite side supplies a path with a unique terminal visit
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def SoleTip (X : Set Z) (u : Z) :=
  ∃ (g : ℝ → Z) (x b y : ℝ), x < y ∧ (x = b ∨ y = b) ∧ ContinuousOn g (Icc x y) ∧
    X = g '' Icc x y ∧ g b = u ∧ ∀ j ∈ Icc x y, g j = u → j = b

structure HighTrace (f : ℝ → Strip) (Q : Set ℝ) (b l r : ℝ) (X : Set Z) : Prop where
  tip : SoleTip X (f b).2
  fromBelow : ∀ v ∈ X, ∃ j ∈ insert b Q, (f j).1 < l ∧ (f j).2 = v
  near : ∃ ρ > 0, ∀ j ∈ insert b Q, dist (f j).2 (f b).2 < ρ →
    r < (f j).1 ∨ ((f j).1 < l ∧ (f j).2 ∈ X)

variable {A b C e i j l r : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem trace_high (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r) :
    ∃ X, HighTrace f Q b l r X := by
  obtain ⟨k,w⟩ := And.intro h.compact.2 h.sub.2
  have mb : b ∈ insert b Q := mem_insert _ _
  have lc := (h.tk.cont.fst.mono w b mb).eventually (gt_mem_nhds s.lower)
  obtain ⟨x,y,lt,g,m,b0,t⟩ := h.windows.2.window mb rfl lc
  let X := shadow f (Icc x y)
  refine ⟨X,⟨fun i => (f i).2,x,b,y,lt,b0 rfl,h.tk.cont.snd.mono (g.trans w),rfl,rfl,?_⟩,?_,?_⟩
  · intro j mj eq
    rcases g mj with e|n
    · exact e
    exact ((s.high j n eq).not_ge ((t j mj).le.trans s.width.le)).elim
  · rintro _ ⟨j,mj,rfl⟩
    exact ⟨j,g mj,t j mj,rfl⟩
  apply localize (p := fun j => r < (f j).1 ∨ ((f j).1 < l ∧ (f j).2 ∈ X))
    k (h.tk.cont.snd.mono w)
  intro j mj eq
  rcases mj with rfl|m0
  · exact (eventually_mem_set.mpr m).mono fun j mj => Or.inr ⟨t j mj,j,mj,rfl⟩
  exact ((h.tk.cont.fst.mono w j (mem_insert_of_mem _ m0)).eventually
    (lt_mem_nhds (s.high j m0 eq))).mono fun _ u => Or.inl u

theorem meet_once {E X : Set Z} (s : Slice f A b C P Q F l r)
    (ord : WholeBefore f P Q) (a : LowTrace f P b l r E) (c : HighTrace f Q b l r X) :
    E ∩ X ⊆ {(f b).2} := by
  rintro v ⟨m,n⟩
  obtain ⟨i,⟨mi,hi⟩,ei⟩ := a.inside m
  obtain ⟨j,mj,hj,ej⟩ := c.fromBelow _ n
  rcases mi with rfl|p
  · exact ei.symm
  rcases mj with rfl|q
  · exact ej.symm
  exact (hj.not_ge (hi.1.trans (ord i p j q (ei.trans ej.symm)))).elim

theorem inner_band (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r)
    (hit : (f b).2 ∈ shadow f (portion f (insert b P) l r)) :
    ∃ a c, l < a ∧ a ≤ c ∧ c < r ∧
      ∃ ρ > 0, ∀ i ∈ portion f (insert b P) l r, dist (f i).2 (f b).2 < ρ →
        (f i).1 ∈ Icc a c := by
  obtain ⟨k,m⟩ := And.intro h.compact.1 h.sub.1
  let D := portion f (insert b P) l r
  have kd : IsCompact D := compact_portion k (h.tk.cont.mono m) _ _
  have sub : D ⊆ Icc A C := fun _ a => m a.1
  have c := h.tk.cont.mono sub
  let Y := D ∩ (fun i => (f i).2) ⁻¹' {(f b).2}
  have ky : IsCompact Y := kd.of_isClosed_subset
    (c.snd.preimage_isClosed_of_isClosed kd.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨i,mi,y⟩ := hit
  have n : i ∈ Y := ⟨mi,y⟩
  have cont : ContinuousOn (fun i => (f i).1) Y := c.fst.mono inter_subset_left
  obtain ⟨v,mv,low⟩ := ky.exists_isMinOn ⟨_,n⟩ cont
  obtain ⟨w,mw,high⟩ := ky.exists_isMaxOn ⟨_,n⟩ cont
  obtain ⟨a,la,av⟩ := exists_between (mv.1.2.1.lt_of_ne (s.left v (sub mv.1) mv.2).symm)
  obtain ⟨d,wd,dr⟩ := exists_between (mw.1.2.2.lt_of_ne (s.right w (sub mw.1) mw.2))
  refine ⟨a,d,la,(av.trans_le (low mw)).le.trans wd.le,dr,
    localize (p := fun i => (f i).1 ∈ Icc a d) kd c.snd ?_⟩
  intro j mj eq
  have j0 : j ∈ Y := ⟨mj,eq⟩
  exact ((c.fst j mj).eventually (Ioo_mem_nhds
    (av.trans_le (low j0)) ((high j0).trans_lt wd))).mono fun _ u => Ioo_subset_Icc_self u

end
end Tame.Tip
end

/-! ## Intrexagon.CylinderTip -/
section

/-!
# A single planar separation used in the core of a height band
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

structure Shuttle (M : Strip ≃ₜ Strip) (u : Z) (l r ρ : ℝ) : Prop where
  approx : PL.Made M
  vertical : ∀ x, (M x).1 = x.1
  out : ∀ x ∉ band l r, M x = x
  stop : ∀ x : Strip, ρ ≤ dist x.2 u → M x = x

def CylinderSeparation : Prop :=
  ∀ {u E X}, IsCompact E → IsPreconnected E → u ∈ E → (∃ v ∈ E, v ≠ u) →
    SoleTip X u → E ∩ X ⊆ {u} →
    ∀ l a c r : ℝ, l < a → a ≤ c → c < r → ∀ ρ > 0,
      ∃ M, Shuttle M u l r ρ ∧ ∀ x : Strip, x.1 ∈ Icc a c → x.2 ∈ E → (M x).2 ∉ X

variable {A b C e i j l r z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}
  {M : Strip ≃ₜ Strip}
variable {ρ : ℝ}

theorem Shuttle.stays (w : Shuttle M u l r ρ) {x : Strip} (h : dist x.2 u < ρ) :
    dist (M x).2 u < ρ := by
  by_contra! n
  have e := M.injective (w.stop (M x) n)
  rw [e] at n
  exact h.not_ge n

theorem Shuttle.small (w : Shuttle M u l r ρ) (pos : 0 < δ) (sz : ρ ≤ δ/2) :
    Stack.Small M δ := by
  intro x
  rcases lt_or_ge (dist x.2 u) ρ with a|a
  · rw [Prod.dist_eq,w.vertical,dist_self,max_lt_iff]
    refine ⟨pos,(dist_triangle_right _ _ u).trans_lt ?_⟩
    exact (add_lt_add ((w.stays a).trans_le sz) (a.trans_le sz)).trans_eq (add_halves δ)
  rw [w.stop x a,dist_self]
  exact pos

theorem idle (s : Slice f A b C P Q F l r) (ord : WholeBefore f P Q)
    (miss : (f b).2 ∉ shadow f (portion f (insert b P) l r)) (pos : 0 < δ) :
    ∃ M, BandMove f b P Q F (band l r) δ M := by
  refine ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => (dist_self _).trans_lt pos,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro i mi mb j (rfl|mj) eq
  · exact (miss ⟨i,⟨mem_insert_of_mem _ mi,Ioo_subset_Icc_self mb⟩,eq⟩).elim
  exact ord i mi j mj eq

theorem one_band (move : CylinderSeparation) : BandMoves := by
  intro f A b C P Q F l r h ord s δ pos
  by_cases hit : (f b).2 ∈ shadow f (portion f (insert b P) l r)
  swap
  · exact idle s ord hit pos
  obtain ⟨E,lo⟩ := trace_low h s hit
  obtain ⟨X,hi⟩ := trace_high h s
  obtain ⟨a,c,la,ac,cr,γ,pg,k⟩ := inner_band h s hit
  obtain ⟨α,pa,y⟩ := lo.near
  obtain ⟨β,pb,w⟩ := hi.near
  let ρ := min (min α β) (min γ (δ/2))
  have pρ : 0 < ρ := lt_min (lt_min pa pb) (lt_min pg (half_pos pos))
  have ra : ρ ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have rb : ρ ≤ β := (min_le_left _ _).trans (min_le_right _ _)
  have rg : ρ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have rd : ρ ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M,t,clear⟩ := move lo.comp lo.conn lo.hit lo.other hi.tip (meet_once s ord lo hi)
    l a c r la ac cr ρ pρ
  refine ⟨M,t.approx,t.small pos rd,fun x m => t.out _ (fun xm => s.safe _ xm m),t.out,
    fun x h => t.stop x (rd.trans ((half_le_self pos.le).trans h)),?_,?_⟩
  · intro j mj
    rcases lt_or_ge (dist (f j).2 (f b).2) ρ with d|d
    · apply t.out
      intro e
      exact (w _ mj (d.trans_le rb)).elim
        (fun z => z.not_ge e.2.le) (fun z => z.1.not_ge e.1.le)
    exact t.stop _ d
  intro i mi mb j mj eq
  rw [t.vertical]
  rcases lt_or_ge (dist (f i).2 (f b).2) ρ with d|d
  · have ne := t.stays d
    rw [eq] at ne
    rcases w _ mj (ne.trans_le rb) with high|low
    · exact (mb.2.trans high).le
    have im : i ∈ portion f (insert b P) l r := ⟨mem_insert_of_mem _ mi,Ioo_subset_Icc_self mb⟩
    exact (clear _ (k i im (d.trans_le rg)) (y i im (d.trans_le ra)) (eq.symm ▸ low.2)).elim
  rw [t.stop _ d] at eq
  rcases mj with rfl|q
  · exact (d.not_gt (by rw [eq,dist_self]; exact pρ)).elim
  exact ord _ mi _ q eq

theorem repair_of_cylinder (move : CylinderSeparation) : TipRepair := repair (one_band move)

end
end Tame.Tip
end

/-! ## Intrexagon.LiftSections -/
section

/-!
# Approximation commutes with extension along the height axis
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def onPlanes (h : Z ≃ₜ Z) : Strip ≃ₜ Strip := (Homeomorph.refl ℝ).prodCongr h

theorem onPlanes_approx {h : Z ≃ₜ Z} (w : PL.Made h) : PL.Made (onPlanes h) :=
  w.carry

def shrink (u : Z) (s : ℝ) (v : Z) := s • (v-u) + u

theorem shrink_one (u v : Z) : shrink u 1 v = v := by
  rw [shrink,one_smul,sub_add_cancel]

theorem shrink_inv (u : Z) (v : Z) {s : ℝ} (n : s ≠ 0) :
    shrink u s⁻¹ (shrink u s v) = v := by
  simp only [shrink,add_sub_cancel_right,inv_smul_smul₀ n,sub_add_cancel]

theorem shrink_other (u : Z) (v : Z) {s : ℝ} (n : s ≠ 0) :
    shrink u s (shrink u s⁻¹ v) = v := by
  simpa only [inv_inv] using shrink_inv u v (inv_ne_zero n)

theorem shrink_dist (u v w : Z) (s : ℝ) :
    dist (shrink u s v) (shrink u s w) = |s| * dist v w := by
  simp only [shrink,dist_add_right,dist_smul₀,dist_sub_right,Real.norm_eq_abs]

theorem shrink_rad (u v : Z) (s : ℝ) : dist (shrink u s v) u = |s| * dist v u := by
  simpa only [show shrink u s u = u by simp [shrink]] using shrink_dist u v u s

theorem shrink_approx (u : Z) {s : ℝ → ℝ} (pos : ∀ t, 0 < s t) (c : Continuous s) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ ∀ x, H x = (x.1,shrink u (s x.1) x.2) := by
  obtain ⟨H,w,g⟩ := sections s (fun t => u - s t • u) c
    (continuous_const.sub (c.smul continuous_const)) pos
  refine ⟨H,w,fun x => ?_⟩
  rw [g,shrink,smul_sub]
  congr 1
  abel

end
end Tame.Tip
end

/-! ## Intrexagon.PlanePinch -/
section

/-!
# Rescaling a supported plane homeomorphism down to the identity
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {h : Z ≃ₜ Z} {u v : Z} {ρ s : ℝ}

def Supported (h : Z ≃ₜ Z) (u : Z) (ρ : ℝ) := ∀ v, ρ ≤ dist v u → h v = v

theorem Supported.symm (o : Supported h u ρ) : Supported h.symm u ρ :=
  fun v x => h.symm_apply_eq.mpr (o _ x).symm

theorem Supported.stays (o : Supported h u ρ) (n : dist v u < ρ) : dist (h v) u < ρ := by
  by_contra! e
  rw [h.injective (o _ e)] at e
  exact n.not_ge e

theorem Supported.bound (o : Supported h u ρ) (pos : 0 < ρ) (v : Z) :
    dist (h v) v ≤ 2 * ρ := by
  rcases lt_or_ge (dist v u) ρ with a|a
  · exact (dist_triangle_right _ _ u).trans ((add_le_add (o.stays a).le a.le).trans_eq
      (two_mul _).symm)
  rw [o _ a,dist_self]
  positivity

def pinch (h : Z ≃ₜ Z) (u : Z) (s : ℝ) (v : Z) : Z :=
  if s = 0 then v else shrink u s (h (shrink u s⁻¹ v))

theorem pinch_one (h : Z ≃ₜ Z) (u v : Z) : pinch h u 1 v = h v := by
  simp [pinch,shrink_one]

theorem pinch_undo (h : Z ≃ₜ Z) (u : Z) (s : ℝ) (v : Z) :
    pinch h.symm u s (pinch h u s v) = v := by
  by_cases n : s = 0
  · simp [pinch,n]
  simp only [pinch,ite_eq_right n,shrink_inv _ _ n,Homeomorph.symm_apply_apply,shrink_other _ _ n]

theorem Supported.pinch_fixed (o : Supported h u ρ) (le : |s| ≤ 1) (d : ρ ≤ dist v u) :
    pinch h u s v = v := by
  by_cases n : s = 0
  · simp [pinch,n]
  have p : ρ ≤ dist (shrink u s⁻¹ v) u := by
    rw [shrink_rad,abs_inv]
    exact d.trans (le_mul_of_one_le_left dist_nonneg
      (one_le_inv₀ (abs_pos.mpr n) |>.mpr le))
  rw [pinch,ite_eq_right n,o _ p,shrink_other _ _ n]

theorem Supported.pinch_bound (o : Supported h u ρ) (pos : 0 < ρ) (v : Z) (s : ℝ) :
    dist (pinch h u s v) v ≤ |s| * (2 * ρ) := by
  by_cases n : s = 0
  · simp [pinch,n]
  have a := shrink_dist u (h (shrink u s⁻¹ v)) (shrink u s⁻¹ v) s
  rw [shrink_other _ _ n] at a
  rw [pinch,ite_eq_right n,a]
  exact mul_le_mul_of_nonneg_left (o.bound pos _) (abs_nonneg _)

def tube (h : Z ≃ₜ Z) (u : Z) (s : ℝ → ℝ) (x : Strip) : Strip :=
  (x.1,pinch h u (s x.1) x.2)

theorem tube_undo (h : Z ≃ₜ Z) (u : Z) (s : ℝ → ℝ) :
    Function.LeftInverse (tube h.symm u s) (tube h u s) :=
  fun _ => Prod.ext rfl (pinch_undo _ _ _ _)

theorem tube_approx (ap : PL.Made h) (u : Z) {s : ℝ → ℝ} (pos : ∀ t, 0 < s t)
    (c : Continuous s) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ (M : Strip → Strip) = tube h u s ∧
      (M.symm : Strip → Strip) = tube h.symm u s := by
  obtain ⟨H,w,k⟩ := shrink_approx u pos c
  have f (x : Strip) : H.symm x = (x.1,shrink u (s x.1)⁻¹ x.2) := by
    apply H.symm_apply_eq.mpr
    rw [k]
    exact Prod.ext rfl (shrink_other _ _ (pos _).ne').symm
  have t (g : Z ≃ₜ Z) (x : Strip) : H (onPlanes g (H.symm x)) = tube g u s x := by
    rw [f,k]
    change (x.1,shrink u (s x.1) (g (shrink u (s x.1)⁻¹ x.2))) = _
    rw [tube,pinch,ite_eq_right (pos _).ne']
  exact ⟨(H.symm.trans (onPlanes h)).trans H,(w.symm.trans (onPlanes_approx ap)).trans w,
    funext (t h),funext (t h.symm)⟩

theorem Supported.limit (o : Supported h u ρ) (pos : 0 < ρ) {a : ℕ → ℝ}
    (pa : ∀ n, 0 < a n) (ta : Tendsto a atTop (𝓝 0)) {s : ℝ → ℝ} (p : ∀ x, 0 ≤ s x) :
    TendstoUniformly (fun n => tube h u (fun t => max (s t) (a n))) (tube h u s) atTop := by
  have t : Tendsto (fun n => a n * (2*ρ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ta.mul_const (2*ρ)
  apply tendstoUniformly_iff.mpr
  intro ε pe
  filter_upwards [t.eventually (gt_mem_nhds (half_pos pe))] with n hn x
  change a n * (2*ρ) < ε/2 at hn
  rw [tube,tube,Prod.dist_eq,max_lt_iff,dist_self]
  refine ⟨pe,?_⟩
  change dist (pinch h u (s x.1) x.2) (pinch h u (max (s x.1) (a n)) x.2) < ε
  rcases le_total (a n) (s x.1) with m|m
  · rwa [max_eq_left m,dist_self]
  rw [max_eq_right m]
  have b := o.pinch_bound pos x.2 (s x.1)
  have c := o.pinch_bound pos x.2 (a n)
  rw [abs_of_nonneg (p _)] at b
  rw [abs_of_pos (pa n)] at c
  have d := b.trans (mul_le_mul_of_nonneg_right m (by positivity))
  exact (dist_triangle_right _ _ x.2).trans_lt
    ((add_lt_add (d.trans_lt hn) (c.trans_lt hn)).trans_eq (add_halves ε))

theorem Supported.taper (o : Supported h u ρ) (ap : PL.Made h) (pos : 0 < ρ)
    {s : ℝ → ℝ} (c : Continuous s) (p : ∀ x, 0 ≤ s x) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ (M : Strip → Strip) = tube h u s := by
  obtain ⟨a,_,m,t⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have pa : ∀ n, 0 < a n := fun n => (m n).1
  choose G g e r using fun n => tube_approx ap u
    (fun x => (pa n).trans_le (le_max_right (s x) _)) (c.max continuous_const)
  have f : TendstoUniformly (fun n => (G n : Strip → Strip)) (tube h u s) atTop := by
    simp only [e]
    exact o.limit pos pa t p
  have b : TendstoUniformly (fun n => ((G n).symm : Strip → Strip)) (tube h.symm u s) atTop := by
    simp only [r]
    exact o.symm.limit pos pa t p
  let M : Strip ≃ₜ Strip :=
    ⟨⟨tube h u s,tube h.symm u s,tube_undo _ _ _,tube_undo h.symm _ _⟩,
      f.continuous (Frequently.of_forall fun n => (G n).continuous),
      b.continuous (Frequently.of_forall fun n => (G n).symm.continuous)⟩
  have settled : PL.Settles G M := by
    intro D od b
    by_cases l : ∃ x ∈ D, 0 < s x.1
    · obtain ⟨x,hd,q⟩ := l
      let v := s x.1 / 2
      have vp : 0 < v := half_pos q
      refine ⟨D ∩ {y : Strip | v < s y.1},inter_subset_left,
        od.inter (isOpen_lt continuous_const (c.comp continuous_fst)),⟨x,hd,half_lt_self q⟩,?_⟩
      filter_upwards [t.eventually (gt_mem_nhds vp)] with n dn y hy
      change G n y = tube h u s y
      rw [e,tube,tube,max_eq_left ((show a n < v from dn).trans hy.2).le]
    push Not at l
    obtain ⟨x,dx,nx⟩ := off_column od b u
    let v := dist x.2 u / 2
    have vp : 0 < v := half_pos (dist_pos.mpr nx)
    have ta : Tendsto (fun n => a n * ρ) atTop (𝓝 0) := by simpa using t.mul_const ρ
    refine ⟨D ∩ {y : Strip | v < dist y.2 u},inter_subset_left,
      od.inter (isOpen_lt continuous_const (continuous_snd.dist continuous_const)),
      ⟨x,dx,half_lt_self (dist_pos.mpr nx)⟩,?_⟩
    filter_upwards [ta.eventually (gt_mem_nhds vp)] with n dn y hy
    have z : s y.1 = 0 := le_antisymm (l y hy.1) (p _)
    have w : ρ ≤ dist (shrink u (a n)⁻¹ y.2) u := by
      rw [shrink_rad,abs_inv,abs_of_pos (pa n),le_inv_mul_iff₀ (pa n)]
      exact ((show a n * ρ < v from dn).trans hy.2).le
    change G n y = tube h u s y
    rw [e,tube,tube,z,max_eq_right (pa n).le,pinch,pinch,ite_eq_right (pa n).ne',
      o _ w,shrink_other _ _ (pa n).ne',ite_eq_left rfl]
  exact ⟨M,PL.Made.uniform g settled f b,rfl⟩

end
end Tame.Tip
end

/-! ## Intrexagon.PlanarTip -/
section

/-!
# The entire last repair reduced to pure plane separation
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def PlanarSeparation : Prop :=
  ∀ {u E X}, IsCompact E → IsPreconnected E → u ∈ E → (∃ v ∈ E, v ≠ u) →
    SoleTip X u → E ∩ X ⊆ {u} → ∀ ρ > 0,
      ∃ h : Z ≃ₜ Z, PL.Made h ∧ Supported h u ρ ∧ ∀ v ∈ E, h v ∉ X

theorem cutoff {l a c r : ℝ} (la : l < a) (cr : c < r) :
    ∃ s : ℝ → ℝ, Continuous s ∧ (∀ t, s t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ Icc a c, s t = 1) ∧ ∀ t ∉ Ioo l r, s t = 0 := by
  let s (t : ℝ) := max 0 (min 1 (min ((t-l)/(a-l)) ((r-t)/(r-c))))
  refine ⟨s,by unfold s; fun_prop,fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,
    ?_,?_⟩
  · intro t m
    have v : 1 ≤ (t-l)/(a-l) := (one_le_div (sub_pos.mpr la)).mpr (sub_le_sub m.1 le_rfl)
    have w : 1 ≤ (r-t)/(r-c) := (one_le_div (sub_pos.mpr cr)).mpr (sub_le_sub_left m.2 _)
    unfold s
    rw [min_eq_left (le_min v w),max_eq_right zero_le_one]
  intro t n
  apply max_eq_left
  rcases le_or_gt t l with e|e
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr la.le)))
  have k : r ≤ t := le_of_not_gt fun a => n ⟨e,a⟩
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (sub_nonneg.mpr cr.le)))

theorem cylinder (p : PlanarSeparation) : CylinderSeparation := by
  intro u E X ec con hit more t meet l a c r la _ cr ρ pos
  obtain ⟨h,g,w,v⟩ := p ec con hit more t meet ρ pos
  obtain ⟨s,d,b,full,off⟩ := cutoff la cr
  obtain ⟨M,a,e⟩ := w.taper g pos d (fun x => (b x).1)
  refine ⟨M,⟨a,?_,?_,?_⟩,?_⟩
  · intro x
    rw [e,tube]
  · intro x n
    rw [e,tube,off _ n]
    simp [pinch]
  · intro x n
    rw [e,tube,w.pinch_fixed (by rw [abs_of_nonneg (b _).1]; exact (b _).2) n]
  intro x m z
  rw [e,tube,full _ m,pinch_one]
  exact v x.2 z

theorem repair_of_planar (p : PlanarSeparation) : TipRepair := repair_of_cylinder (cylinder p)

end
end Tame.Tip
end

/-! ## PlaneCell -/
section

/-! Closed squares on an integer lattice of mesh r. -/
namespace Tame.PlaneHull
open Set
noncomputable section

def cell (r : ℝ) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc (r*i.1) (r*i.1+r) ×ˢ Icc (r*i.2) (r*i.2+r)

def center (r : ℝ) (i : ℤ × ℤ) : ℝ × ℝ := (r*i.1+r/2,r*i.2+r/2)

end
end Tame.PlaneHull
end

/-! ## PlaneGridBound -/
section

/-! Only finitely many closed cells of a fixed positive mesh meet a compact set. -/
namespace Tame.PlaneHull
open Set Metric
local notation "P" => (ℝ × ℝ)

theorem grid_finite {r : ℝ} (p : 0 < r) {K : Set P} (cp : IsCompact K) :
    {i : ℤ × ℤ | (cell r i ∩ K).Nonempty}.Finite := by
  obtain ⟨B,sub⟩ := cp.isBounded.subset_closedBall 0
  let I := Icc ⌊(-B-r)/r⌋ ⌊B/r⌋
  have bound {x : ℝ} {i : ℤ} (hx : ‖x‖ ≤ B) (hi : x ∈ Icc (r*i) (r*i+r)) :
      i ∈ I := by
    rw [Real.norm_eq_abs,abs_le] at hx
    obtain ⟨lo,up⟩ := hi
    have a : (-B-r)/r ≤ (i : ℝ) := (div_le_iff₀ p).mpr (by linarith)
    have b : (i : ℝ) ≤ B/r := (le_div_iff₀ p).mpr (by linarith)
    exact ⟨by simpa using Int.floor_mono a,by simpa using Int.floor_mono b⟩
  have finite : I.Finite := finite_Icc _ _
  apply (finite.prod finite).subset
  rintro i ⟨x,hx,hk⟩
  have sm := sub hk
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at sm
  exact ⟨bound sm.1 hx.1,bound sm.2 hx.2⟩

end Tame.PlaneHull
end

/-! ## SeparatorLift -/
section

/-! The frontier of a path component of an open set lies outside that set. -/
namespace Tame
open Set Topology
noncomputable section
local notation "𝕋" => AddCircle (1:ℝ)
variable {X : Type*} [TopologicalSpace X] {a b : X}

variable [LocallyPathConnectedSpace X]

theorem frontier_reached {U : Set X} (o : IsOpen U) (a : X) :
    frontier (pathComponentIn U a) ⊆ Uᶜ := by
  intro x hx hxU
  have nx : x ∉ pathComponentIn U a := by
    simpa only [(o.pathComponentIn a).interior_eq] using! hx.2
  obtain ⟨y,hy,hya⟩ := mem_closure_iff.mp hx.1 _ (o.pathComponentIn x)
    (mem_pathComponentIn_self hxU)
  exact nx ((show JoinedIn U a y from hya).trans (show JoinedIn U x y from hy).symm)

end
end Tame
end

/-! ## PlaneHull -/
section

/-!
# Filling a planar compactum inside one complementary domain

An open connected region contains a compact connected neighborhood of
each of its compact subsets. For a complementary domain of a continuum,
one may also fill in all holes except the one containing the continuum.
-/
namespace Tame.PlaneHull
open Set Topology Metric
local notation "P" => ℝ × ℝ
variable {U E K T : Set P} {a q : P}

theorem enlarge_interior (op : IsOpen U) (cu : IsPathConnected U)
    (cp : IsCompact E) (sub : E ⊆ U) :
    ∃ T, E ⊆ interior T ∧ T ⊆ U ∧ IsCompact T ∧ IsConnected T := by
  obtain ⟨a,ha⟩ := cu.nonempty
  have patch (x : E) : ∃ V : Set P, V ∈ 𝓝 x.val ∧ a ∈ V ∧
      V ⊆ U ∧ IsCompact V ∧ IsConnected V := by
    obtain ⟨r,p,b⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (sub x.property))
    obtain ⟨γ,hγ⟩ := cu.joinedIn a ha x.val (sub x.property)
    have mem : x.val ∈ closedBall x.val r := mem_closedBall_self p.le
    refine ⟨range γ ∪ closedBall x.val r,
      Filter.mem_of_superset (closedBall_mem_nhds _ p) subset_union_right,
      Or.inl ⟨0,γ.source⟩,union_subset (range_subset_iff.mpr hγ) b,
      (isCompact_range γ.continuous).union (isCompact_closedBall _ _),?_⟩
    exact (isConnected_range γ.continuous).union ⟨x.val,⟨1,γ.target⟩,mem⟩
      ((convex_closedBall _ _).isConnected ⟨x.val,mem⟩)
  choose V nh av uv kv cv using patch
  obtain ⟨s,hs⟩ := cp.elim_nhds_subcover_nhdsSet'
    (fun x hx => V ⟨x,hx⟩) (fun x hx => nh ⟨x,hx⟩)
  let W := ⋃ x ∈ s, V x
  have kw : IsCompact W := s.isCompact_biUnion fun x _ => kv x
  refine ⟨insert a W,?_,insert_subset ha (iUnion₂_subset fun x _ => uv x),
    kw.insert a,⟨a,mem_insert _ _⟩,isPreconnected_of_forall a ?_⟩
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hs _ hx) (subset_insert _ _)
  rintro y (rfl|hy)
  · exact ⟨{_},singleton_subset_iff.mpr (mem_insert _ _),rfl,rfl,isPreconnected_singleton⟩
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hy
  exact ⟨V x,(subset_biUnion_of_mem hx).trans (subset_insert _ _),av x,h,(cv x).2⟩

def fill (T : Set P) (q : P) := (pathComponentIn Tᶜ q)ᶜ

theorem subset_fill (T : Set P) (q : P) : T ⊆ fill T q :=
  fun _ h p => pathComponentIn_subset p h

theorem fill_closed (cl : IsClosed T) (q : P) : IsClosed (fill T q) :=
  (cl.isOpen_compl.pathComponentIn q).isClosed_compl

theorem exterior_connected (hq : q ∉ T) : IsPathConnected (fill T q)ᶜ := by
  rw [fill,compl_compl]
  exact isPathConnected_pathComponentIn hq

theorem fill_connected (cl : IsClosed T) (ct : IsConnected T) (q : P) :
    IsConnected (fill T q) := by
  obtain ⟨x,hx⟩ := ct.nonempty
  have sub := subset_fill T q
  refine ⟨⟨x,sub hx⟩,isPreconnected_of_forall x ?_⟩
  intro y hy
  by_cases yT : y ∈ T
  · exact ⟨T,sub,hx,yT,ct.2⟩
  let V := pathComponentIn Tᶜ y
  have p : IsPathConnected V := isPathConnected_pathComponentIn yT
  have v : V ⊆ fill T q := fun _ h g =>
    hy (JoinedIn.trans g (JoinedIn.symm h))
  have ne : V ≠ univ := fun eq => pathComponentIn_subset
    (show x ∈ V from eq.symm ▸ mem_univ _) hx
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨p.nonempty,ne⟩
  have zT : z ∈ T := not_not.mp (frontier_reached cl.isOpen_compl y hz)
  exact ⟨T ∪ closure V,union_subset sub (closure_minimal v (fill_closed cl q)),
    Or.inl hx,Or.inr (subset_closure (mem_pathComponentIn_self yT)),
    ct.2.union z zT hz.1 p.isConnected.2.closure⟩

theorem fill_subset (cl : IsClosed T) (sub : T ⊆ U) (co : IsConnected Uᶜ)
    (hq : q ∉ U) : fill T q ⊆ U := by
  have ih : Uᶜ ⊆ Tᶜ := compl_subset_compl.mpr sub
  have reach : Uᶜ ⊆ connectedComponentIn Tᶜ q :=
    co.2.subset_connectedComponentIn hq ih
  have pc := cl.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (ih hq))
  have all : Uᶜ ⊆ pathComponentIn Tᶜ q := reach.trans
    (pc.subset_pathComponentIn (mem_connectedComponentIn (ih hq)) (connectedComponentIn_subset _ _))
  exact fun _ h => not_not.mp (fun n => h (all n))

theorem hull (cl : IsClosed K) (ck : IsConnected K) (hq : q ∈ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact T) (ct : IsConnected T) (sub : T ⊆ pathComponentIn Kᶜ a) :
    T ⊆ fill T q ∧ fill T q ⊆ pathComponentIn Kᶜ a ∧ IsCompact (fill T q) ∧
      IsConnected (fill T q) ∧ IsPathConnected (fill T q)ᶜ := by
  have out : q ∉ pathComponentIn Kᶜ a := subset_fill K a hq
  have s := fill_subset cp.isClosed sub (fill_connected cl ck a) out
  exact ⟨subset_fill T q,s,isCompact_iff_isClosed_bounded.mpr ⟨fill_closed cp.isClosed q,
    bounded.subset s⟩,fill_connected cp.isClosed ct q,exterior_connected (fun h => out (sub h))⟩

end Tame.PlaneHull
end

/-! ## PlaneTiling -/
section

/-!
# Filling preserves closed grid cells

Off the old boundary each newly added point lies in a tile whose
interior is connected and disjoint from the old tiles. Hence the entire
tile belongs to the filled set, including its boundary by closure.
-/
namespace Tame.PlaneHull
open Set
local notation "P" => ℝ × ℝ

variable {T : Set P} {q : P}

/-- A tile disjoint from T in its interior is either contained in the
fill or has no new point in the fill. -/
theorem tile_subset_fill (cl : IsClosed T) {V : Set P}
    (cv : IsPreconnected (interior V)) (dense : closure (interior V) = V)
    (off : Disjoint (interior V) T) {x : P} (hx : x ∈ V)
    (inF : x ∈ fill T q) (out : x ∉ T) : V ⊆ fill T q := by
  let U := pathComponentIn Tᶜ q
  have bd : closure U ∩ Tᶜ ⊆ U := by
    intro y hy
    by_contra no
    have fr : y ∈ frontier U := ⟨hy.1,fun m => no (interior_subset m)⟩
    exact (frontier_reached cl.isOpen_compl q fr) hy.2
  have h : interior V ⊆ fill T q := by
    intro y hy u
    have sub : interior V ⊆ U :=
      cv.subset_of_closure_inter_subset (cl.isOpen_compl.pathComponentIn q)
        ⟨y,hy,u⟩ (fun _ h => bd ⟨h.1,disjoint_left.mp off h.2⟩)
    exact inF (bd ⟨closure_mono sub (dense.symm ▸ hx),out⟩)
  exact dense ▸ closure_minimal h (fill_closed cl q)

variable {r : ℝ}

theorem cell_compact (r : ℝ) (i : ℤ × ℤ) : IsCompact (cell r i) :=
  isCompact_Icc.prod isCompact_Icc

theorem cell_interior (r : ℝ) (i : ℤ × ℤ) :
    interior (cell r i) = Ioo (r*i.1) (r*i.1+r) ×ˢ Ioo (r*i.2) (r*i.2+r) := by
  rw [cell,interior_prod_eq,interior_Icc,interior_Icc]

theorem center_mem (p : 0 < r) (i : ℤ × ℤ) : center r i ∈ interior (cell r i) := by
  rw [cell_interior]
  simp only [center,Set.mem_prod,Set.mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cell_dense (p : 0 < r) (i : ℤ × ℤ) :
    closure (interior (cell r i)) = cell r i := by
  rw [cell_interior,closure_prod_eq,closure_Ioo (by linarith),closure_Ioo (by linarith),cell]

theorem cell_inside_connected (r : ℝ) (i : ℤ × ℤ) :
    IsPreconnected (interior (cell r i)) := by
  rw [cell_interior]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

private theorem index_eq (p : 0 < r) {a b : ℤ} {x : ℝ}
    (u : x ∈ Ioo (r*a) (r*a+r)) (v : x ∈ Icc (r*b) (r*b+r)) : a = b := by
  rcases lt_trichotomy a b with l|e|l
  · have h : (a:ℝ) + 1 ≤ b := by exact_mod_cast (Int.add_one_le_of_lt l)
    linarith [mul_le_mul_of_nonneg_left h p.le,u.2,v.1]
  · exact e
  have h : (b:ℝ) + 1 ≤ a := by exact_mod_cast (Int.add_one_le_of_lt l)
  linarith [mul_le_mul_of_nonneg_left h p.le,u.1,v.2]

theorem cell_unique (p : 0 < r) {i j : ℤ × ℤ} {x : P}
    (u : x ∈ interior (cell r i)) (v : x ∈ cell r j) : i = j := by
  rw [cell_interior] at u
  exact Prod.ext (index_eq p u.1 v.1) (index_eq p u.2 v.2)

theorem cell_cover (p : 0 < r) (x : P) : ∃ i, x ∈ cell r i := by
  have mem (y : ℝ) : y ∈ Icc (r*⌊y/r⌋) (r*⌊y/r⌋+r) := by
    constructor
    · rw [mul_comm]
      exact (le_div_iff₀ p).mp (Int.floor_le _)
    have h := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (y/r))
    linarith
  exact ⟨(⌊x.1/r⌋,⌊x.2/r⌋),mem _,mem _⟩

theorem fill_cell_union (p : 0 < r) (cl : IsClosed T) (q : P)
    (cover : ∀ x ∈ T, ∃ i, x ∈ cell r i ∧ cell r i ⊆ T) :
    fill T q = ⋃ i ∈ {j | center r j ∈ fill T q}, cell r i := by
  have far {i} (off : ¬cell r i ⊆ T) : Disjoint (interior (cell r i)) T := by
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨j,hj,jt⟩ := cover y h
    exact off ((cell_unique p hy hj).symm ▸ jt)
  have all (i) (x) (hx : x ∈ cell r i) (f : x ∈ fill T q)
      (out : x ∉ T) : cell r i ⊆ fill T q :=
    tile_subset_fill cl (cell_inside_connected r i) (cell_dense p i)
      (far (fun h => out (h hx))) hx f out
  apply Subset.antisymm
  · intro x hx
    by_cases h : x ∈ T
    · obtain ⟨i,hi,s⟩ := cover x h
      exact mem_iUnion₂.mpr ⟨i,subset_fill T q (s (interior_subset (center_mem p i))),hi⟩
    obtain ⟨i,hi⟩ := cell_cover p x
    exact mem_iUnion₂.mpr ⟨i,all i x hi hx h (interior_subset (center_mem p i)),hi⟩
  refine iUnion₂_subset fun i h => ?_
  by_cases s : cell r i ⊆ T
  · exact s.trans (subset_fill _ _)
  exact all i _ (interior_subset (center_mem p i)) h (disjoint_left.mp (far s) (center_mem p i))

end Tame.PlaneHull
end

/-! ## PlaneGridCover -/
section

/-! Retain every closed cell meeting the given connected compactum.
Each has small diameter and meets the compactum, keeping their union
connected and inside the prescribed open set. -/
namespace Tame.PlaneHull
open Set Metric
local notation "P" => (ℝ × ℝ)

private theorem cell_distance {r : ℝ} {i : ℤ × ℤ} {x y : P}
    (hx : x ∈ cell r i) (hy : y ∈ cell r i) : dist x y ≤ r := by
  have small {a b c : ℝ} (u : a ∈ Icc c (c+r)) (v : b ∈ Icc c (c+r)) : dist a b ≤ r := by
    rw [Real.dist_eq,abs_le]
    obtain ⟨s,t⟩ := u
    obtain ⟨l,h⟩ := v
    constructor <;> linarith
  rw [Prod.dist_eq]
  exact max_le (small hx.1 hy.1) (small hx.2 hy.2)

theorem grid_cover {T U : Set P} (cp : IsCompact T) (ct : IsConnected T)
    (op : IsOpen U) (sub : T ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ s : Finset (ℤ × ℤ), T ⊆ (⋃ i ∈ s, cell r i) ∧
      (⋃ i ∈ s, cell r i) ⊆ U ∧ IsCompact (⋃ i ∈ s, cell r i) ∧
      IsConnected (⋃ i ∈ s, cell r i) := by
  obtain ⟨δ,hd,inc⟩ := cp.exists_thickening_subset_open op sub
  let r := δ/2
  have p : 0 < r := half_pos hd
  have finite := grid_finite p cp
  let s := finite.toFinset
  have meet (i) (hi : i ∈ s) : (cell r i ∩ T).Nonempty := finite.mem_toFinset.mp hi
  have cover : T ⊆ ⋃ i ∈ s, cell r i := by
    intro x hx
    obtain ⟨i,hi⟩ := cell_cover p x
    exact mem_biUnion (finite.mem_toFinset.mpr ⟨x,hi,hx⟩) hi
  refine ⟨r,p,s,cover,?_,s.isCompact_biUnion (fun i _ => cell_compact r i),?_⟩
  · intro x hx
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy,hT⟩ := meet i hi
    exact inc (mem_thickening_iff.mpr ⟨y,hT,(cell_distance mem hy).trans_lt (half_lt_self hd)⟩)
  obtain ⟨a,ha⟩ := ct.nonempty
  refine ⟨⟨a,cover ha⟩,isPreconnected_of_forall a ?_⟩
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx
  have cv : Convex ℝ (cell r i) := (convex_Icc _ _).prod (convex_Icc _ _)
  have conn := (cv.isConnected ⟨x,mem⟩).union (meet i hi) ct
  exact ⟨cell r i ∪ T,union_subset (subset_biUnion_of_mem hi) cover,Or.inr ha,
    Or.inl mem,conn.2⟩

end Tame.PlaneHull
end

/-! ## PlaneGridFill -/
section

/-! A bounded filled union of squares is itself a finite union of
squares from the very same lattice. -/
namespace Tame.PlaneHull
open Set
local notation "P" => ℝ × ℝ

theorem fill_cells {r : ℝ} (p : 0 < r) (s : Finset (ℤ × ℤ)) (q : P)
    (cp : IsCompact (fill (⋃ i ∈ s, cell r i) q)) :
    ∃ t : Finset (ℤ × ℤ), fill (⋃ i ∈ s, cell r i) q = ⋃ i ∈ t, cell r i := by
  let T := ⋃ i ∈ s, cell r i
  have cl : IsClosed T := (s.isCompact_biUnion fun i _ => cell_compact r i).isClosed
  have cover : ∀ x ∈ T, ∃ i, x ∈ cell r i ∧ cell r i ⊆ T := by
    intro x hx
    obtain ⟨i,h,hi⟩ := mem_iUnion₂.mp hx
    exact ⟨i,hi,subset_biUnion_of_mem h⟩
  have fin : {i | center r i ∈ fill T q}.Finite :=
    (grid_finite p cp).subset fun i h => ⟨center r i,interior_subset (center_mem p i),h⟩
  refine ⟨fin.toFinset,?_⟩
  simpa only [Set.Finite.mem_toFinset] using fill_cell_union p cl q cover

end Tame.PlaneHull
end

/-! ## PlaneColumns -/
section

/-!
# Merging lattice squares into columns

Within each vertical strip, use the connected components of the union
of the vertical intervals. Each such component is a closed interval.
At any point at most two strips meet, and in each strip at most one
of the new rectangles contains the point.
-/
namespace Tame
open Set PlaneHull
local notation "P" => (ℝ × ℝ)

private theorem compact_vertical {V : Set ℝ} (cp : IsCompact V)
    {y : ℝ} (hy : y ∈ V) : IsCompact (connectedComponentIn V y) := by
  letI : CompactSpace V := isCompact_iff_compactSpace.mp cp
  rw [connectedComponentIn_eq_image hy]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem plane_columns {r : ℝ} (hr : 0 < r) (t : Finset (ℤ × ℤ)) :
    ∃ s : Finset (Set P), (⋃ i ∈ s, i) = (⋃ i ∈ t, cell r i) ∧
      (∀ i ∈ s, IsCompact i) ∧ (∀ i ∈ s, Convex ℝ i) ∧ (∀ i ∈ s, i.Nonempty) ∧
      (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k) := by
  classical
  let J (n : ℤ) := Icc (r*n) (r*n+r)
  let V (n : ℤ) := ⋃ i ∈ t.filter (fun i => i.1 = n), J i.2
  let R (i : ℤ × ℤ) := J i.1 ×ˢ connectedComponentIn (V i.1) (r*i.2)
  have bot (n : ℤ) : r*n ∈ J n := left_mem_Icc.mpr (le_add_of_nonneg_right hr.le)
  have incl (i) (hi : i ∈ t) : J i.2 ⊆ V i.1 :=
    fun _ h => mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,h⟩
  have sub (i) (hi : i ∈ t) : cell r i ⊆ R i := fun _ h =>
    ⟨h.1,isPreconnected_Icc.subset_connectedComponentIn (bot _) (incl i hi) h.2⟩
  have adj {n m : ℤ} {x : ℝ} (hn : x ∈ J n) (hm : x ∈ J m) : n ≤ m+1 := by
    have h : r*n ≤ r*(m+1:ℝ) := by rw [mul_add,mul_one]; exact hn.1.trans hm.2
    exact_mod_cast (le_of_mul_le_mul_left h hr)
  have diff {i j : ℤ × ℤ} {x : P} (hi : x ∈ R i) (hj : x ∈ R j) (ne : R i ≠ R j) :
      i.1 ≠ j.1 := by
    intro e
    apply ne
    have a := connectedComponentIn_eq (show x.2 ∈ connectedComponentIn (V i.1) (r*i.2) from hi.2)
    have b := connectedComponentIn_eq (show x.2 ∈ connectedComponentIn (V j.1) (r*j.2) from hj.2)
    unfold R
    rw [a,b,e]
  refine ⟨t.image R,?_,?_,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨S,hS,h⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp
        (show x.2 ∈ V i.1 from connectedComponentIn_subset _ _ h.2)
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hj
      exact mem_iUnion₂.mpr ⟨j,mem,show x.1 ∈ J j.1 by rw [eq]; exact h.1,hv⟩
    intro hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨R i,Finset.mem_image_of_mem R hi,sub i hi h⟩
  · intro S hS
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    have cp : IsCompact (V i.1) := (t.filter _).finite_toSet.isCompact_biUnion
      (fun _ _ => isCompact_Icc)
    exact isCompact_Icc.prod (compact_vertical cp (incl i hi (bot _)))
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact (convex_Icc _ _).prod isPreconnected_connectedComponentIn.convex
  · intro S hS
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨(r*i.1,r*i.2),sub i hi ⟨bot _,bot _⟩⟩
  intro I hI J' hJ K hK
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hJ
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hK
  intro ij ik jk
  refine disjoint_left.mpr ?_
  rintro x ⟨hi,hj⟩ hk
  have d₁ := diff hi hj ij
  have d₂ := diff hi hk ik
  have d₃ := diff hj hk jk
  have a := adj hi.1 hj.1
  have b := adj hj.1 hi.1
  have c := adj hi.1 hk.1
  have d := adj hk.1 hi.1
  have e := adj hj.1 hk.1
  have f := adj hk.1 hj.1
  omega

end Tame
end

/-! ## PlaneCellTree -/
section

/-!
# Finite convex covers inside bounded complementary domains

Enlarge the compact set to a connected compact neighborhood. Cover by a
fine square grid, fill the bounded gaps, and merge vertical runs. This
produces connected unions of convex pieces without triple intersections
whose complements are path connected.
-/
namespace Tame.PlaneHull
open Set
local notation "P" => (ℝ × ℝ)

theorem cell_tree {K E : Set P} {a : P}
    (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a) :
    ∃ s : Finset (Set P), E ⊆ interior (⋃ i ∈ s, i) ∧
      (⋃ i ∈ s, i) ⊆ pathComponentIn Kᶜ a ∧
      (∀ i ∈ s, IsCompact i) ∧ (∀ i ∈ s, Convex ℝ i) ∧ (∀ i ∈ s, i.Nonempty) ∧
      (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k) ∧
      IsConnected (⋃ i ∈ s, i) ∧ IsPathConnected (⋃ i ∈ s, i)ᶜ := by
  have op := cl.isOpen_compl.pathComponentIn a
  obtain ⟨T,e,u,c,d⟩ := enlarge_interior op (isPathConnected_pathComponentIn ha) cp sub
  obtain ⟨r,p,t,b,v,k,h⟩ := grid_cover c d op u
  obtain ⟨q,hq⟩ := ck.nonempty
  obtain ⟨f,w,compact,conn,ext⟩ := hull cl ck hq bounded k h v
  obtain ⟨j,eq⟩ := fill_cells p t q compact
  obtain ⟨s,eq',ks,cv,n,no3⟩ := plane_columns p j
  refine ⟨s,?_,?_,ks,cv,n,no3,?_,?_⟩
  · rw [eq',← eq]
    exact e.trans (interior_mono (b.trans f))
  · rwa [eq',← eq]
  · rwa [eq',← eq]
  rwa [eq',← eq]

end Tame.PlaneHull
end

/-! ## PlaneFactor -/
section

/-!
# Factoring circle coordinates through a plane map with finite zero set

Interpolation stays away from zero because the approximation error is
smaller than the length of the unit vector. Lifting
the change of argument along that interpolation gives a real correction.
-/
namespace Tame
open Set WeakSakuma PhaseEdges
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1 : ℝ)

private theorem arg_angleMap (x : 𝕋) : arg (angleMap x : ℂ) = x := by
  rw [arg,dif_pos (angleMap x).coe_ne_zero,Homeomorph.symm_apply_eq]
  apply Circle.ext
  change ‖(angleMap x : ℂ)‖⁻¹ • (angleMap x : ℂ) = (angleMap x : ℂ)
  rw [Circle.norm_coe,inv_one,one_smul]

private theorem correct_argument {X : Type} [TopologicalSpace X]
    (f : C(X,𝕋)) (F : X → ℂ) (cf : Continuous F)
    (near : ∀ x, dist (F x) (angleMap (f x) : ℂ) < 1) :
    (∀ x, F x ≠ 0) ∧ ∃ g : C(X,ℝ), ∀ x, f x = (g x : 𝕋) + arg (F x) := by
  let u (x : X) := (angleMap (f x) : ℂ)
  let S (p : unitInterval × X) := u p.2 + (1-p.1.val) • (F p.2 - u p.2)
  have cs : Continuous S := by
    have c := angleMap.continuous.subtype_val.comp (f.continuous.comp
      (continuous_snd (X := unitInterval)))
    exact c.add ((continuous_const.sub continuous_fst.subtype_val).smul
      ((cf.comp continuous_snd).sub c))
  have nz (p : unitInterval × X) : S p ≠ 0 := by
    intro eq
    have h : dist (S p) (u p.2) < 1 := (segment_near _ _ p.1).trans_lt (near p.2)
    rw [eq,dist_zero_left,show ‖u p.2‖ = 1 from Circle.norm_coe _] at h
    exact (lt_irrefl _ h)
  have nf (x : X) : F x ≠ 0 := by simpa [S] using nz (0,x)
  let H : C(unitInterval × X,𝕋) := ⟨fun p => arg (S p) - arg (F p.2),
    (arg_cont cs nz).sub ((arg_cont cf nf).comp continuous_snd)⟩
  let z := ContinuousMap.const X (0:ℝ)
  have zero (x : X) : H (0,x) = (z x : 𝕋) := by
    change arg (S (0,x)) - arg (F x) = ((0:ℝ) : 𝕋)
    simp [S]
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let G := cov.liftHomotopy H z zero
  refine ⟨nf,⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro x
  have e : (G (1,x) : 𝕋) = arg (S (1,x)) - arg (F x) :=
    congrFun (cov.liftHomotopy_lifts H z zero) (1,x)
  change f x = (G (1,x) : 𝕋) + arg (F x)
  simp [e,S,u,arg_angleMap]

theorem plane_factor {K : Set P} (cp : IsCompact K) (f : C(↥K,𝕋)) :
    ∃ F : P → ℂ, Continuous F ∧ {x | F x = 0}.Finite ∧
      (∀ x : K, F x ≠ 0) ∧ ∃ g : C(↥K,ℝ), ∀ x : K, f x = (g x : 𝕋) + arg (F x) := by
  let h : C(↥K,ℂ) := ⟨fun x => (angleMap (f x) : ℂ),
    angleMap.continuous.subtype_val.comp f.continuous⟩
  have dim : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  let : FiniteDimensional ℝ ℂ := FiniteDimensional.of_finrank_pos (by rw [dim]; decide)
  obtain ⟨F,c,fin,_,ap⟩ := plane_finite_approx dim.ge cp h zero_lt_one
  exact ⟨F,c,fin,correct_argument f (fun x => F x.val) (c.comp continuous_subtype_val) ap⟩

end
end Tame
end

/-! ## PushOpen -/
section

/-!
# Moving a finite set into an open target

An arbitrarily small displacement of a point in a ball is realized by
a homeomorphism supported there. Along a path to the target, the ability
to reach the target is locally constant, even if a closed subset of
the target must remain fixed. Apply this with the previously moved points.
-/
namespace Tame
open Set Topology Metric Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
private theorem perturb {u : E → E} {k : ℝ≥0} (hk : k < 1) (lip : LipschitzWith k u) :
    ∃ h : E ≃ₜ E, ∀ x, h x = x + u x := by
  let f (y x : E) := y - u x
  have c (y : E) : ContractingWith k (f y) := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    dsimp only [f]
    rw [dist_sub_left]
    exact lip.dist_le_mul x z
  let g (y : E) := (c y).fixedPoint (f y)
  have e (y) : f y (g y) = g y := (c y).fixedPoint_isFixedPt
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ct : Continuous (fun z => dist (g y) (f z (g y)) / (1-(k:ℝ))) :=
      (continuous_const.dist (continuous_id.sub continuous_const)).div_const _
    have lt : dist (g y) (f y (g y)) / (1-(k:ℝ)) < ε := by simpa [e] using hε
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds lt)] with z hz
    rw [dist_comm]
    exact ((c z).dist_fixedPoint_le _).trans_lt hz
  have left (x) : g (x + u x) = x := by
    exact ((c _).fixedPoint_unique (show Function.IsFixedPt (f (x + u x)) x from
      add_sub_cancel_right _ _)).symm
  have right (y) : g y + u (g y) = y := (sub_eq_iff_eq_add.mp (e y)).symm
  exact ⟨⟨⟨fun x => x + u x,g,left,right⟩,continuous_id.add lip.continuous,cg⟩, fun _ => rfl⟩

private theorem local_move {K : Set E} (cl : IsClosed K) {x : E} (hx : x ∉ K) :
    ∀ᶠ y in 𝓝 x, ∃ h : E ≃ₜ E, EqOn h id K ∧ h x = y := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds hx)
  filter_upwards [ball_mem_nhds x hr] with y hy
  let w := r⁻¹ • (y - x)
  have small : ‖w‖₊ < 1 := by
    change ‖w‖ < 1
    rw [show w = r⁻¹ • (y-x) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      inv_mul_lt_iff₀ hr,mul_one,←dist_eq_norm]
    exact hy
  let d z := max (r - dist z x) 0
  have ld : LipschitzWith 1 d := by
    have l : LipschitzWith 1 (fun z => r - dist z x) := by
      apply LipschitzWith.of_dist_le_mul
      intro z t
      rw [dist_sub_left]
      exact (LipschitzWith.dist_left x).dist_le_mul z t
    exact l.max_const 0
  have l : LipschitzWith ‖w‖₊ (fun z => d z • w) := by
    apply LipschitzWith.of_dist_le_mul
    intro z t
    rw [dist_eq_norm,←sub_smul,norm_smul,←dist_eq_norm,mul_comm,coe_nnnorm]
    exact mul_le_mul_of_nonneg_left (by simpa using ld.dist_le_mul z t) (norm_nonneg _)
  obtain ⟨h,eh⟩ := perturb small l
  refine ⟨h,?_,?_⟩
  · intro z hz
    have le : r ≤ dist z x := le_of_not_gt fun lt => sub lt hz
    simp [eh,d,max_eq_right (sub_nonpos.mpr le)]
  rw [eh,show d x = r from by simp [d,hr.le]]
  simp [w,smul_inv_smul₀ hr.ne']

theorem push_to_open {K P U : Set E} (cl : IsClosed K) (cp : IsClosed P) (ou : IsOpen U)
    (sub : P ⊆ U) {x y : E} (path : JoinedIn Kᶜ x y) (hy : y ∈ U) :
    ∃ h : E ≃ₜ E, EqOn h id (K ∪ P) ∧ h x ∈ U := by
  let Q (z : E) := ∃ h : E ≃ₜ E, EqOn h id (K ∪ P) ∧ h z ∈ U
  have imm {z} (hz : z ∈ U) : Q z := ⟨Homeomorph.refl _, fun _ _ => rfl, hz⟩
  have step {z w} (g : E ≃ₜ E) (eg : EqOn g id (K ∪ P)) (gw : g z = w) :
      Q w → Q z := by
    rintro ⟨h,eh,hh⟩
    refine ⟨g.trans h,fun t ht => ?_,?_⟩
    · rw [Homeomorph.trans_apply,eg ht,id_eq]
      exact eh ht
    rwa [Homeomorph.trans_apply,gw]
  have local_iff (z : E) (hz : z ∉ K) : ∀ᶠ w in 𝓝 z, Q z ↔ Q w := by
    by_cases mem : z ∈ U
    · exact (ou.eventually_mem mem).mono fun w hw => iff_of_true (imm mem) (imm hw)
    filter_upwards [local_move (cl.union cp) (x := z)
      (fun h => Or.elim h hz (fun p => mem (sub p)))] with w hw
    obtain ⟨g,eg,gw⟩ := hw
    exact ⟨step g.symm (fun t ht => g.symm_apply_eq.mpr (eg ht).symm)
        (g.symm_apply_eq.mpr gw.symm),step g eg gw⟩
  obtain ⟨p,hp⟩ := path
  have e : Q (p 0) ↔ Q (p 1) :=
    PreconnectedSpace.induction₂' (fun s t => Q (p s) ↔ Q (p t))
      (fun s => ((p.continuous.tendsto s).eventually (local_iff (p s) (hp s))).mono
        (fun _ h => ⟨h,h.symm⟩)) ⟨fun _ _ _ h k => h.trans k⟩ 0 1
  rw [p.source,p.target] at e
  exact e.mpr (imm hy)

theorem push_finite_to_open {K U : Set E} (cl : IsClosed K) (ou : IsOpen U)
    (meets : ∀ x ∉ K, ∃ y ∈ U, JoinedIn Kᶜ x y)
    {Z : Set E} (hz : Z.Finite) (dis : Disjoint Z K) :
    ∃ h : E ≃ₜ E, EqOn h id K ∧ ∀ z ∈ Z, h z ∈ U := by
  induction Z, hz using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl _,fun _ _ => rfl,by simp⟩
  | @insert x Z _ fin ih =>
    obtain ⟨g,eg,hg⟩ := ih (dis.mono_left (subset_insert _ _))
    have out : g x ∉ K := by
      intro h
      have e : g x = x := g.injective (eg h)
      exact disjoint_left.mp dis (mem_insert _ _) (e ▸ h)
    obtain ⟨y,hy,path⟩ := meets _ out
    obtain ⟨h,eh,hh⟩ := push_to_open cl (fin.image g).isClosed ou (image_subset_iff.mpr hg)
      path hy
    refine ⟨g.trans h,fun t ht => ?_,?_⟩
    · rw [Homeomorph.trans_apply,eg ht,id_eq]
      exact eh (.inl ht)
    rintro z (rfl|hz)
    · exact hh
    rw [Homeomorph.trans_apply,eh (.inr (mem_image_of_mem _ hz)),id_eq]
    exact hg _ hz

end Tame
end

/-! ## PlanePush -/
section

/-! Move a finite set beyond a prescribed ball while fixing a compact set with path-connected complement. -/
namespace Tame
open Set Metric
local notation "E" => ℝ × ℝ

private theorem far_point (t : ℝ) : ∃ y : E, t < ‖y‖ := by
  refine ⟨(|t|+1,0),lt_of_lt_of_le ?_ (norm_fst_le _)⟩
  change t < ‖|t|+1‖
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self t]

theorem plane_push {K : Set E} (hc : IsCompact K)
    (conn : ∀ a ∉ K, ∀ b ∉ K, JoinedIn Kᶜ a b)
    {Z : Set E} (hz : Z.Finite) (dis : Disjoint Z K) (R : ℝ) :
    ∃ h : E ≃ₜ E, EqOn h id K ∧ ∀ z ∈ Z, h z ∉ closedBall 0 R := by
  obtain ⟨L,hL⟩ := hc.isBounded.exists_norm_le
  obtain ⟨y,hy⟩ := far_point (max L R)
  refine push_finite_to_open hc.isClosed isClosed_closedBall.isOpen_compl ?_ hz dis
  intro x hx
  refine ⟨y,?_,conn x hx y (fun h => (max_lt_iff.mp hy).1.not_ge (hL _ h))⟩
  simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using (max_lt_iff.mp hy).2

end Tame
end

/-! ## PlaneLift -/
section

/-!
# Lifting a circle coordinate on a nonseparating plane compactum

Move the finite zero set outside a closed ball containing the compactum
while fixing the compactum. The argument then lifts on the entire ball.
-/
namespace Tame
open Set WeakSakuma PhaseEdges
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1 : ℝ)

theorem plane_lift_of_nonseparating {K : Set P} (cp : IsCompact K) (conn : ∀ a ∉ K, ∀ b ∉ K, JoinedIn Kᶜ a b)
    (f : C(↥K,𝕋)) : ∃ g : C(↥K,ℝ), ∀ x : K, (g x : 𝕋) = f x := by
  obtain ⟨F,cF,fin,nz,g,eq⟩ := plane_factor cp f
  have dis : Disjoint {x | F x = 0} K :=
    Set.disjoint_left.mpr (fun x e hx => nz ⟨x,hx⟩ e)
  obtain ⟨R,bound⟩ := cp.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : P → P) K)
  let B := Metric.closedBall (0:P) (max 0 R)
  obtain ⟨h,fix,avoid⟩ := plane_push cp conn fin dis (max 0 R)
  let i (x : K) : B := ⟨x.val,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (bound _ x.property).trans (le_max_right _ _)⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  letI : ContractibleSpace B := (convex_closedBall (0:P) (max 0 R)).contractibleSpace
    ⟨0,Metric.mem_closedBall_self (le_max_left _ _)⟩
  let a (x : B) := arg (F (h.symm x.val))
  have ca : Continuous a := by
    apply arg_cont (cF.comp (h.symm.continuous.comp continuous_subtype_val))
    intro x e
    exact avoid _ e ((h.apply_symm_apply x.val).symm ▸ x.property)
  obtain ⟨b,cb,be⟩ := real_lift a ca
  refine ⟨⟨fun x => g x + b (i x),g.continuous.add (cb.comp ci)⟩,?_⟩
  intro x
  have back : h.symm (i x).val = x.val :=
    h.symm_apply_eq.mpr (fix x.property).symm
  have e : (b (i x) : 𝕋) = arg (F (h.symm (i x).val)) := be (i x)
  change ((g x + b (i x) : ℝ) : 𝕋) = f x
  rw [AddCircle.coe_add,e,back,eq x]

end
end Tame
end

/-! ## PlaneBridge -/
section

/-!
# A cut at a chosen intersection

Suppose a compactum admits real lifts of all circle coordinates. If it
is covered by finitely many connected closed pieces and no three meet,
then each edge of the intersection graph is a bridge. Put a real-valued
function on one piece with value one at the chosen intersection and zero
at its other intersections. Modulo one it extends by zero. The lift is
constant on the other pieces and distinguishes the two sides.
-/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1:ℝ)
variable {ι : Type*} {s : Finset ι}

private theorem const_of_zero_phase {S : Set P} (c : IsPreconnected S)
    {f : P → ℝ} (cf : Continuous f) (z : ∀ x ∈ S, (f x : 𝕋) = 0)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp c
  exact (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp (cf.comp continuous_subtype_val)
    (fun a b => (z _ a.property).trans (z _ b.property).symm) ⟨x,hx⟩ ⟨y,hy⟩

theorem plane_bridge (A : ι → Set P)
    (cp : ∀ i ∈ s, IsCompact (A i)) (conn : ∀ i ∈ s, IsConnected (A i))
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (A i ∩ A j) (A k))
    (exterior : ∀ a ∉ ⋃ i ∈ s, A i, ∀ b ∉ ⋃ i ∈ s, A i, JoinedIn (⋃ i ∈ s, A i)ᶜ a b)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (edge : (A i ∩ A j).Nonempty) :
    ∃ D : Set ι, i ∈ D ∧ j ∉ D ∧
      ∀ k ∈ s, ∀ l ∈ s, k ∈ D → l ∉ D → (A k ∩ A l).Nonempty → k = i ∧ l = j := by
  classical
  let K := ⋃ k ∈ s, A k
  let U := ⋃ k ∈ s.erase i, A k
  let B := ⋃ k ∈ (s.erase i).erase j, A k
  have cK : IsCompact K := s.finite_toSet.isCompact_biUnion cp
  have cU : IsCompact U := (s.erase i).finite_toSet.isCompact_biUnion
    (fun k hk => cp k (Finset.mem_of_mem_erase hk))
  have cB : IsCompact B := ((s.erase i).erase j).finite_toSet.isCompact_biUnion
    (fun k hk => cp k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
  have sub (k) (hk : k ∈ s) : A k ⊆ K := fun _ h => mem_iUnion₂.mpr ⟨k,hk,h⟩
  have inB {k} (hk : k ∈ s) (ki : k ≠ i) (kj : k ≠ j) : A k ⊆ B :=
    fun _ h => mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨kj,Finset.mem_erase.mpr ⟨ki,hk⟩⟩,h⟩
  have dis : Disjoint (A i ∩ B) (A i ∩ A j) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx.2
    obtain ⟨kj,ki⟩ := Finset.mem_erase.mp hk
    obtain ⟨kn,ks⟩ := Finset.mem_erase.mp ki
    exact disjoint_left.mp (no3 i hi j hj k ks ne kn.symm kj.symm) hy hxk
  have ci := (cp i hi).isClosed
  obtain ⟨g,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed (ci.inter cB.isClosed)
    (ci.inter (cp j hj).isClosed) dis
  let f (x : P) : 𝕋 := if x ∈ A i then (g x : 𝕋) else 0
  have fi (x) (hx : x ∈ A i) : f x = (g x : 𝕋) := if_pos hx
  have fu (x) (hx : x ∈ U) : f x = 0 := by
    by_cases h : x ∈ A i
    · rw [fi x h]
      obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx
      obtain ⟨ki,ks⟩ := Finset.mem_erase.mp hk
      by_cases kj : k = j
      · subst k
        rw [show g x = 1 from h1 ⟨h,hxk⟩,AddCircle.coe_period]
      rw [show g x = 0 from h0 ⟨h,inB ks ki kj hxk⟩,AddCircle.coe_zero]
    exact if_neg h
  have cf : ContinuousOn f K := by
    have a : ContinuousOn f (A i) :=
      ((AddCircle.continuous_mk' (1:ℝ)).comp g.continuous).continuousOn.congr (fun _ h => fi _ h)
    have b : ContinuousOn f U := continuousOn_const.congr (fun _ h => fu _ h)
    apply (a.union_of_isClosed b ci cU.isClosed).mono
    intro x hx
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx
    by_cases e : k = i
    · exact Or.inl (e ▸ hxk)
    exact Or.inr (mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨e,hk⟩,hxk⟩)
  obtain ⟨v,hv⟩ := plane_lift_of_nonseparating cK exterior ⟨K.restrict f,cf.restrict⟩
  obtain ⟨h,he⟩ := v.exists_restrict_eq cK.isClosed
  have hf (x) (hx : x ∈ K) : (h x : 𝕋) = f x := by
    rw [show h x = v ⟨x,hx⟩ from DFunLike.congr_fun he ⟨x,hx⟩]
    exact hv ⟨x,hx⟩
  obtain ⟨p,hp,hq⟩ := edge
  let r := h p - g p
  have onI (x) (hx : x ∈ A i) : h x - g x = r := by
    refine const_of_zero_phase (conn i hi).2 (h.continuous.sub g.continuous) ?_ hx hp
    intro y hy
    change ((h y - g y : ℝ) : 𝕋) = 0
    rw [AddCircle.coe_sub,hf _ (sub i hi hy),fi _ hy,sub_self]
  have other {k} (hk : k ∈ s) (ki : k ≠ i) {x y : P} (hx : x ∈ A k) (hy : y ∈ A k) :
      h x = h y := by
    refine const_of_zero_phase (conn k hk).2 h.continuous ?_ hx hy
    exact fun z hz => (hf _ (sub k hk hz)).trans
      (fu _ (mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨ki,hk⟩,hz⟩))
  let D := {k | k = i ∨ ∀ x ∈ A k, h x = r}
  refine ⟨D,Or.inl rfl,?_,?_⟩
  · intro dj
    have e : h p = h p - g p := (Or.resolve_left dj ne.symm) p hq
    rw [show g p = 1 from h1 ⟨hp,hq⟩] at e
    linarith
  rintro k hk l hl dk dl ⟨x,hx,hy⟩
  have li : l ≠ i := fun e => dl (Or.inl e)
  have away : h x ≠ r := fun e => dl (Or.inr (fun y hyl => (other hl li hyl hy).trans e))
  have ki : k = i := Or.resolve_right dk (fun a => away (a x hx))
  subst k
  refine ⟨rfl,?_⟩
  by_contra lj
  apply away
  simpa only [show g x = 0 from h0 ⟨hx,inB hl li lj hy⟩,sub_zero] using onI x hx

end Tame
end

/-! ## PlaneLeaf -/
section

/-!
# A leaf in every nonempty subfamily

Among subsets with at most one outgoing edge, take one of least positive
cardinality. Its distinguished vertex has no other internal neighbor,
since cutting such an edge would give a smaller subset of the same kind.
-/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)
variable {ι : Type*} {s : Finset ι}

def outgoing (A : ι → Set P) (t u : Finset ι) :=
  ∃ i ∈ u, ∃ b : ι, ∀ k ∈ u, ∀ l ∈ t, l ∉ u → (A k ∩ A l).Nonempty → k = i ∧ l = b

private theorem leaf_within (A : ι → Set P)
    (cp : ∀ i ∈ s, IsCompact (A i)) (conn : ∀ i ∈ s, IsConnected (A i))
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (A i ∩ A j) (A k))
    (exterior : ∀ a ∉ ⋃ i ∈ s, A i, ∀ b ∉ ⋃ i ∈ s, A i, JoinedIn (⋃ i ∈ s, A i)ᶜ a b)
    {t : Finset ι} (sub : t ⊆ s) {z : Finset ι} (zt : z ⊆ t) (all : outgoing A t z) :
    ∃ i ∈ z, ∀ j ∈ t, ∀ k ∈ t, i ≠ j → i ≠ k →
      (A i ∩ A j).Nonempty → (A i ∩ A k).Nonempty → j = k := by
  classical
  obtain ⟨u,hu,minimal⟩ := (z.powerset.filter (outgoing A t)).exists_min_image Finset.card
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),all⟩⟩
  obtain ⟨ut,i,hi,b,edge⟩ := Finset.mem_filter.mp hu
  have uz := Finset.mem_powerset.mp ut
  have inside := uz.trans zt
  have hit := inside hi
  have only (j) (hj : j ∈ t) (ij : i ≠ j) (touch : (A i ∩ A j).Nonempty) :
      j = b := by
    by_cases ju : j ∈ u
    · obtain ⟨D,dj,di,cut⟩ := plane_bridge A cp conn no3 exterior
        (sub hj) (sub hit) ij.symm (by rwa [inter_comm])
      let v := u.filter (· ∈ D)
      have vu : v ⊆ u := Finset.filter_subset _ _
      have lt : v ⊂ u := Finset.ssubset_def.mpr
        ⟨vu,fun h => di (Finset.mem_filter.mp (h hi)).2⟩
      have ok : outgoing A t v := by
        refine ⟨j,Finset.mem_filter.mpr ⟨ju,dj⟩,i,?_⟩
        intro k hk l hl out adj
        obtain ⟨ku,kd⟩ := Finset.mem_filter.mp hk
        have lu : l ∈ u := by
          by_contra n
          exact di ((edge k ku l hl n adj).1 ▸ kd)
        exact cut k (sub (inside ku)) l (sub hl) kd
          (fun ld => out (Finset.mem_filter.mpr ⟨lu,ld⟩)) adj
      exact ((Finset.card_lt_card lt).not_ge (minimal v (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (vu.trans uz),ok⟩))).elim
    exact (edge i hi j hj ju touch).2
  exact ⟨i,uz hi,fun j hj k hk ij ik a c => (only j hj ij a).trans (only k hk ik c).symm⟩

theorem plane_other_leaf (A : ι → Set P)
    (cp : ∀ i ∈ s, IsCompact (A i)) (conn : ∀ i ∈ s, IsConnected (A i))
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (A i ∩ A j) (A k))
    (exterior : ∀ a ∉ ⋃ i ∈ s, A i, ∀ b ∉ ⋃ i ∈ s, A i, JoinedIn (⋃ i ∈ s, A i)ᶜ a b)
    {t : Finset ι} (sub : t ⊆ s) {r j : ι} (hr : r ∈ t) (hj : j ∈ t)
    (jr : j ≠ r) (adj : (A j ∩ A r).Nonempty) :
    ∃ i ∈ t, i ≠ r ∧ ∀ j ∈ t, ∀ k ∈ t, i ≠ j → i ≠ k →
      (A i ∩ A j).Nonempty → (A i ∩ A k).Nonempty → j = k := by
  classical
  obtain ⟨D,dj,dr,cut⟩ := plane_bridge A cp conn no3 exterior (sub hj) (sub hr) jr adj
  let z := t.filter (· ∈ D)
  have zt : z ⊆ t := Finset.filter_subset _ _
  have ok : outgoing A t z := by
    refine ⟨j,Finset.mem_filter.mpr ⟨hj,dj⟩,r,?_⟩
    intro k hk l hl nz h
    exact cut k (sub (zt hk)) l (sub hl) (Finset.mem_filter.mp hk).2
      (fun e => nz (Finset.mem_filter.mpr ⟨hl,e⟩)) h
  obtain ⟨i,hi,leaf⟩ := leaf_within A cp conn no3 exterior sub zt ok
  exact ⟨i,zt hi,fun e => dr (e ▸ (Finset.mem_filter.mp hi).2),leaf⟩

end Tame
end

/-! ## PlanePrune -/
section

/-! A terminal piece attaches to the rest through a single connected
neighbor. Removing it therefore leaves a connected union. -/
namespace Tame.PlaneEngulf
open Set
local notation "P" => (ℝ × ℝ)

theorem connected_removal {L R N : Set P} (cl : IsClosed L) (cr : IsClosed R)
    (conn : IsConnected (L ∪ R)) (cn : IsConnected N)
    (sub : N ⊆ R) (touch : L ∩ R ⊆ N) : IsConnected R := by
  refine ⟨cn.nonempty.mono sub,isPreconnected_closed_iff.mpr ?_⟩
  intro C D cc cd cover hit hit'
  by_contra bad
  have step (X Y : Set P) (cx : IsClosed X) (cy : IsClosed Y) (cov : R ⊆ X ∪ Y)
      (hx : (R ∩ X).Nonempty) (hy : (R ∩ Y).Nonempty) (none : ¬(R ∩ (X ∩ Y)).Nonempty) :
      (N ∩ X).Nonempty := by
    have all : L ∪ R ⊆ (R ∩ X) ∪ (L ∪ Y) := by
      rintro x (h|h)
      · exact Or.inr (Or.inl h)
      exact (cov h).elim (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr (Or.inr e))
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    obtain ⟨z,_,⟨zr,zx⟩,zl|zy⟩ := isPreconnected_closed_iff.mp conn.2
      _ _ (cr.inter cx) (cl.union cy) all ⟨x,Or.inr hx.1,hx⟩ ⟨y,Or.inr hy.1,Or.inr hy.2⟩
    · exact ⟨z,touch ⟨zl,zr⟩,zx⟩
    exact (none ⟨z,zr,zx,zy⟩).elim
  have hc := step C D cc cd cover hit hit' bad
  have hd := step D C cd cc (by rwa [union_comm]) hit' hit (by rwa [inter_comm D])
  obtain ⟨x,hx,h⟩ := isPreconnected_closed_iff.mp cn.2 _ _ cc cd (sub.trans cover) hc hd
  exact bad ⟨x,sub hx,h⟩

def region (s : Finset (Set P)) := ⋃ i ∈ s, i

variable {s t : Finset (Set P)} {L : Set P}
open scoped Classical

theorem cover (h : L ∈ t) : region t = L ∪ region (t.erase L) := by
  unfold region
  ext x
  simp only [mem_iUnion,mem_union,Finset.mem_erase]
  constructor
  · rintro ⟨N,hn,hx⟩
    by_cases e : N = L
    · exact Or.inl (e ▸ hx)
    exact Or.inr ⟨N,⟨e,hn⟩,hx⟩
  rintro (hx|⟨N,⟨_,hn⟩,hx⟩)
  · exact ⟨L,h,hx⟩
  exact ⟨N,hn,hx⟩

theorem neighbor (cp : ∀ i ∈ t, IsCompact i) (ne : ∀ i ∈ t, i.Nonempty)
    (conn : IsConnected (region t)) (hl : L ∈ t) (other : (t.erase L).Nonempty) :
    ∃ N ∈ t.erase L, (N ∩ L).Nonempty := by
  have cr : IsClosed (region (t.erase L)) :=
    ((t.erase L).isCompact_biUnion (f := id) (fun i hi => cp i (Finset.mem_of_mem_erase hi))).isClosed
  rw [cover hl] at conn
  obtain ⟨N,hn⟩ := other
  obtain ⟨x,hx⟩ := ne N (Finset.mem_of_mem_erase hn)
  have rx : x ∈ region (t.erase L) := mem_iUnion₂.mpr ⟨N,hn,hx⟩
  obtain ⟨y,hy⟩ := ne L hl
  obtain ⟨z,_,hz,rz⟩ := isPreconnected_closed_iff.mp conn.2 _ _ (cp L hl).isClosed cr
    (Subset.refl _) ⟨y,Or.inl hy,hy⟩ ⟨x,Or.inr rx,rx⟩
  obtain ⟨M,hm,mz⟩ := mem_iUnion₂.mp rz
  exact ⟨M,hm,z,mz,hz⟩

theorem prune (cp : ∀ i ∈ s, IsCompact i) (conn : ∀ i ∈ s, IsConnected i)
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k)
    (ext : IsPathConnected (region s)ᶜ) (sub : t ⊆ s) (ct : IsConnected (region t))
    {r : Set P} (hr : r ∈ t) (other : (t.erase r).Nonempty) :
    ∃ L ∈ t, L ≠ r ∧ ∃ N ∈ t.erase L, (L ∩ N).Nonempty ∧
      IsConnected (region (t.erase L)) ∧ L ∩ region (t.erase L) ⊆ N ∧
      Disjoint L (region ((t.erase L).erase N)) := by
  have c (i) (hi : i ∈ t) := cp i (sub hi)
  have n (i) (hi : i ∈ t) := (conn i (sub hi)).nonempty
  obtain ⟨J,hj,adj⟩ := neighbor c n ct hr other
  obtain ⟨jr,jt⟩ := Finset.mem_erase.mp hj
  obtain ⟨L,hl,lr,leaf⟩ := plane_other_leaf id cp conn no3
    (fun a ha b hb => ext.joinedIn a ha b hb) sub hr jt jr adj
  obtain ⟨N,hn,h⟩ := neighbor c n ct hl ⟨r,Finset.mem_erase.mpr ⟨lr.symm,hr⟩⟩
  have edge : (L ∩ N).Nonempty := by rwa [inter_comm]
  obtain ⟨nl,nt⟩ := Finset.mem_erase.mp hn
  have same {M : Set P} (hm : M ∈ t.erase L) (touch : (L ∩ M).Nonempty) : M = N :=
    leaf _ (Finset.mem_of_mem_erase hm) _ nt (Finset.mem_erase.mp hm).1.symm nl.symm touch edge
  have hit : L ∩ region (t.erase L) ⊆ N := by
    rintro x ⟨xl,xr⟩
    obtain ⟨M,hm,xm⟩ := mem_iUnion₂.mp xr
    exact same hm ⟨x,xl,xm⟩ ▸ xm
  refine ⟨L,hl,lr,N,hn,edge,?_,hit,?_⟩
  · have cr : IsClosed (region (t.erase L)) :=
      ((t.erase L).isCompact_biUnion (f := id) (fun i hi => c i (Finset.mem_of_mem_erase hi))).isClosed
    exact connected_removal (c L hl).isClosed cr ((cover hl) ▸ ct) (conn N (sub nt))
      (fun _ hx => mem_iUnion₂.mpr ⟨N,hn,hx⟩) hit
  refine disjoint_left.mpr ?_
  intro x xl xr
  obtain ⟨M,hm,xm⟩ := mem_iUnion₂.mp xr
  obtain ⟨mn,mt⟩ := Finset.mem_erase.mp hm
  exact mn (same mt ⟨x,xl,xm⟩)

end Tame.PlaneEngulf
end

/-! ## Intrexagon.PlanarSlide -/
section

/-!
# Planar homeomorphisms from small Lipschitz displacements
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

theorem second_coord {a : Z → ℝ} (c : Continuous a) {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (inc : ∀ x y : Z, x.1 = y.1 → x.2 < y.2 → x.2 + a x < y.2 + a y) :
    ∃ X : Z ≃ₜ Z, PL.Made X ∧ ∀ x, X x = (x.1,x.2 + a x) := by
  let T := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toHomeomorph
  have t : PL.Made T := (PL.linear (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).made
  obtain ⟨G,g,e⟩ := rising_product (c.comp T.continuous) (fun x => bd (T x))
    (fun x y same lt => inc (T x) (T y) same lt)
  refine ⟨(T.symm.trans G).trans T,(t.symm.trans g).trans t,?_⟩
  intro x
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,Function.comp_apply,Homeomorph.apply_symm_apply]
  rfl

theorem shift {w : Z → Z} (c : Continuous w)
    {M : ℝ} (bd : ∀ x, ‖w x‖ ≤ M)
    (lip : ∀ x y : Z, 2 * dist (w x) (w y) ≤ dist x y) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ ∀ x, H x = x + w x := by
  have b (x : Z) : |(w x).1| ≤ M ∧ |(w x).2| ≤ M := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using bd x
  obtain ⟨X,a,h⟩ := rising_product c.fst (fun x => (b x).1)
    (fun x y => (drift_pair (lip x y)).1)
  have step' (x y : Z) (q : x.1 = y.1) (lt : x.2 < y.2) :
      x.2 + (w (X.symm x)).2 < y.2 + (w (X.symm y)).2 := by
    obtain ⟨u,rfl⟩ := X.surjective x
    obtain ⟨v,rfl⟩ := X.surjective y
    rw [X.symm_apply_apply,X.symm_apply_apply]
    rw [h,h] at q lt ⊢
    exact (drift_pair (lip u v)).2 q lt
  obtain ⟨Y,d,k⟩ := second_coord (c.snd.comp X.symm.continuous)
    (fun x => (b (X.symm x)).2) step'
  refine ⟨X.trans Y,a.trans d,?_⟩
  intro x
  rw [Homeomorph.trans_apply,k,Function.comp_apply,X.symm_apply_apply,h]
  rfl

end
end Tame.Engulf
end

/-! ## Intrexagon.ConvexShift -/
section

/-!
# A small contraction supported in a prescribed collar
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {L U V : Set Z} {p : Z}

theorem nudge (k : IsCompact L) (hp : p ∈ L) (op : IsOpen U) (sub : L ⊆ U) :
    ∃ (H : Z ≃ₜ Z) (q : ℝ), PL.Made H ∧ 0 < q ∧ q < 1 ∧ EqOn H id Uᶜ ∧
       (∀ x, H x ∈ segment ℝ p x) ∧ ∀ x ∈ L, H x = p + q • (x-p) := by
  obtain ⟨d,hd,w⟩ := k.exists_thickening_subset_open op sub
  obtain ⟨B,hB,b⟩ := (k.isBounded.thickening (δ := d)).subset_closedBall_lt 0 p
  let r (x : Z) := max 0 (d - infDist x L)
  have lr : LipschitzWith 1 r := by
    apply LipschitzWith.const_max
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_left]
    exact (lipschitz_infDist_pt L).dist_le_mul x y
  have m (x) : r x ∈ Icc 0 d := ⟨le_max_left _ _,max_le hd.le (sub_le_self _ infDist_nonneg)⟩
  have near {x} (h : r x ≠ 0) : x ∈ thickening d L :=
    (mem_thickening_iff_infDist_lt ⟨p,hp⟩).mpr (sub_pos.mp
      ((lt_max_iff.mp ((m x).1.lt_of_ne h.symm)).resolve_left (lt_irrefl _)))
  have bound {x} (h : r x ≠ 0) : ‖p-x‖ ≤ B := (dist_eq_norm_sub' x p) ▸ mem_closedBall.mp (b (near h))
  let f (x) := r x • (p-x)
  have df (x y) : dist (f x) (f y) ≤ (B+d) * dist x y := by
    wlog le : r y ≤ r x generalizing x y
    · rw [dist_comm,dist_comm x]
      exact this y x (not_le.mp le).le
    by_cases h : r x = 0
    · have hy := le_antisymm (le.trans_eq h) (m y).1
      simp only [f,h,hy,zero_smul,dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
    apply (dist_triangle _ (r y • (p-x)) _).trans
    apply (add_le_add (dist_pair_smul _ _ _) (dist_smul_pair _ _ _)).trans
    rw [dist_zero_right,dist_zero_right,Real.norm_of_nonneg (m y).1,dist_sub_left,
      add_mul,mul_comm B]
    exact add_le_add (mul_le_mul (by simpa using lr.dist_le_mul x y) (bound h)
      (norm_nonneg _) dist_nonneg) (mul_le_mul_of_nonneg_right (m y).2 dist_nonneg)
  have t : 0 < 2 * (B+d) := by positivity
  obtain ⟨a,ha,u⟩ := exists_between (show 0 < 1 / (2 * (B+d)) by positivity)
  have small := (lt_div_iff₀ t).mp u
  have ad : a*d < 1 := by nlinarith
  let g := fun x => a • f x
  have c : Continuous g := (lr.continuous.smul (continuous_const.sub continuous_id)).const_smul a
  have bd (x) : ‖g x‖ ≤ a*(d*B) := by
    by_cases h : r x = 0
    · simp [g,f,h]; positivity
    rw [show g x = a • r x • (p-x) from rfl,norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (m x).1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (m x).2 (bound h) (norm_nonneg _) hd.le) ha.le
  have lip (x y) : 2 * dist (g x) (g y) ≤ dist x y := by
    unfold g
    rw [dist_smul₀,Real.norm_of_nonneg ha.le]
    calc
      _ ≤ 2 * (a * ((B+d) * dist x y)) := by
        gcongr; exact df x y
      _ = (a * (2 * (B+d))) * dist x y := by ring
      _ ≤ _ := mul_le_of_le_one_left dist_nonneg small.le
  obtain ⟨H,e,v⟩ := shift c bd lip
  refine ⟨H,1-a*d,e,sub_pos.mpr ad,sub_lt_self _ (by positivity),?_,?_,?_⟩
  · intro x u
    have h : r x = 0 := Classical.byContradiction fun t => u (w (near t))
    simp [v,g,f,h]
  · intro x
    rw [segment_symm ℝ p x,segment_eq_image',v]
    exact ⟨a * r x,⟨mul_nonneg ha.le (m x).1,(mul_le_mul_of_nonneg_left
      (m x).2 ha.le).trans ad.le⟩,by simp only [mul_smul,g,f]⟩
  intro x l
  have h : r x = d := by simp [r,infDist_zero_of_mem l,hd.le]
  simp only [v,g,f,h,sub_smul,one_smul,mul_smul,smul_sub]
  abel

theorem contract (k : IsCompact L) (cv : Convex ℝ L) (hp : p ∈ L) (op : IsOpen U)
    (sub : L ⊆ U) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ EqOn H id Uᶜ ∧ MapsTo H L V ∧
      ∀ N, Convex ℝ N → p ∈ N → MapsTo H N N := by
  obtain ⟨H,q,ap,pos,sm,e,m,g⟩ := nudge k hp op sub
  have fixed (n : ℕ) : ∃ G : Z ≃ₜ Z, PL.Made G ∧ EqOn G id Uᶜ ∧
      (∀ N, Convex ℝ N → p ∈ N → MapsTo G N N) ∧
      ∀ x ∈ L, G x = p + q^n • (x-p) := by
    induction n with
    | zero =>
      exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Z)).made,
        fun _ _ => rfl,fun _ _ _ _ y => y,fun x _ => by simp⟩
    | succ n ih =>
      obtain ⟨G,a,v,b,w⟩ := ih
      refine ⟨G.trans H,a.trans ap,fun _ u => (congrArg H (v u)).trans (e u),?_,?_⟩
      · exact fun N c z x y => c.segment_subset z (b N c z y) (m (G x))
      intro x l
      rw [Homeomorph.trans_apply,g _ (b L cv hp l),w x l,add_sub_cancel_left,smul_smul,pow_succ']
  obtain ⟨r,hr,d⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds pv)
  obtain ⟨B,b⟩ := k.isBounded.subset_closedBall p
  have t : Tendsto (fun n : ℕ => q^n*B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le sm).mul_const B
  obtain ⟨n,lt⟩ := (t.eventually (gt_mem_nhds hr)).exists
  obtain ⟨G,a,v,w,u⟩ := fixed n
  refine ⟨G,a,v,?_,w⟩
  intro x mx
  apply d
  rw [mem_ball,u x mx,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (pow_nonneg pos.le _),
    ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp (b mx))
    (pow_nonneg pos.le _)).trans_lt lt

end
end Tame.Engulf
end

/-! ## Intrexagon.MarkRemoval -/
section

/-!
# A connected marked region during leaf removal
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

open PlaneEngulf
open scoped Classical
variable {L N R W V U B : Set Z} {p : Z}

theorem leaf_center (cl : IsClosed L) (cr : IsClosed R) (cn : Convex ℝ N)
    (cw : IsClosed W) (vw : Convex ℝ W) (adj : (L ∩ N).Nonempty)
    (sub : N ⊆ R) (touch : L ∩ R ⊆ N) (c : IsConnected (W ∩ (L ∪ R)))
    (root : p ∈ W ∩ R) :
    IsConnected (W ∩ R) ∧ ∃ q ∈ L ∩ N, (L ∩ W).Nonempty → q ∈ W := by
  by_cases hit : (L ∩ W).Nonempty
  swap
  · have e : W ∩ (L ∪ R) = W ∩ R := by
      ext x
      exact ⟨fun m => ⟨m.1,m.2.resolve_left (fun l => hit ⟨x,l,m.1⟩)⟩,
        fun m => ⟨m.1,Or.inr m.2⟩⟩
    obtain ⟨q,m⟩ := adj
    exact ⟨e ▸ c,q,m,fun u => (hit u).elim⟩
  obtain ⟨x,l,w⟩ := hit
  obtain ⟨q,⟨qw,_⟩,ql,qr⟩ := isPreconnected_closed_iff.mp c.2 L R cl cr
    inter_subset_right ⟨x,⟨w,Or.inl l⟩,l⟩ ⟨p,⟨root.1,Or.inr root.2⟩,root.2⟩
  have qn := touch ⟨ql,qr⟩
  rw [inter_union_distrib_left] at c
  refine ⟨connected_removal (cw.inter cl) (cw.inter cr) c
    ((vw.inter cn).isConnected ⟨q,qw,qn⟩) (inter_subset_inter_right _ sub) ?_,q,⟨ql,qn⟩,fun _ => qw⟩
  exact fun _ a => ⟨a.1.1,touch ⟨a.1.2,a.2.2⟩⟩

theorem place_leaf (cl : IsCompact L) (vl : Convex ℝ L) (vn : Convex ℝ N)
    (cb : IsClosed B) (dis : Disjoint L B) (op : IsOpen U) (sub : L ⊆ U)
    {O : Set Z} (ov : IsOpen O) (inside : N ∪ B ⊆ O)
    (protect : Convex ℝ V) (mark : W ⊆ V)
    (space : (L ∩ closure V).Nonempty → (L ∩ W).Nonempty)
    (center : ∃ q ∈ L ∩ N, (L ∩ W).Nonempty → q ∈ W) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (L ∪ (N ∪ B)) O ∧
      MapsTo F V V := by
  obtain ⟨q,⟨ql,qn⟩,qw⟩ := center
  have su : L ⊆ U \ B := fun _ m => ⟨sub m,disjoint_left.mp dis m⟩
  have main : ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id (U \ B)ᶜ ∧ MapsTo F L O ∧
      MapsTo F N N ∧ MapsTo F V V := by
    by_cases y : (L ∩ closure V).Nonempty
    · obtain ⟨F,w,e,m,k⟩ := contract cl vl ql (op.sdiff cb) su ov (inside (Or.inl qn))
      exact ⟨F,w,e,m,k N vn qn,k V protect (mark (qw (space y)))⟩
    have a : L ⊆ (U \ B) \ closure V := fun _ m => ⟨su m,fun z => y ⟨_,m,z⟩⟩
    obtain ⟨F,w,e,m,k⟩ := contract cl vl ql ((op.sdiff cb).sdiff isClosed_closure)
      a ov (inside (Or.inl qn))
    refine ⟨F,w,fun _ n => e (fun u => n u.1),m,k N vn qn,?_⟩
    intro x mx
    rw [e (show x ∈ ((U \ B) \ closure V)ᶜ from fun a => a.2 (subset_closure mx))]
    exact mx
  obtain ⟨F,w,e,m,n,v⟩ := main
  refine ⟨F,w,fun _ a => e (fun z => a z.1),?_,v⟩
  rintro x (l|a|b)
  · exact m l
  · exact inside (Or.inl (n a))
  have z : F x = x := e (fun u => u.2 b)
  rw [z]
  exact inside (Or.inr b)

end
end Tame.Engulf
end

/-! ## Intrexagon.MarkedTree -/
section

/-!
# Pruning a planar cell tree while preserving a convex mark
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

open PlaneEngulf
open scoped Classical

structure Tree (s : Finset (Set Z)) : Prop where
  cp : ∀ i ∈ s, IsCompact i
  cv : ∀ i ∈ s, Convex ℝ i
  ne : ∀ i ∈ s, i.Nonempty
  no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k
  conn : IsConnected (region s)
  ext : IsPathConnected (region s)ᶜ

variable {s t : Finset (Set Z)} {L N O W V U r : Set Z} {p : Z}

theorem Tree.compact (tree : Tree s) (sub : t ⊆ s) : IsCompact (region t) :=
  t.isCompact_biUnion (f := id) (fun i hi => tree.cp i (sub hi))

theorem Tree.shrink (tree : Tree s)
    (cw : IsClosed W) (vw : Convex ℝ W) (pw : p ∈ W)
    (protect : Convex ℝ V) (mark : W ⊆ V)
    (space : ∀ L ∈ s, (L ∩ closure V).Nonempty → (L ∩ W).Nonempty)
    (op : IsOpen U) (sub : region s ⊆ U) (ov : IsOpen O) (pv : p ∈ O) (pr : p ∈ r)
    (t : Finset (Set Z)) (ts : t ⊆ s) (ct : IsConnected (region t)) (rt : r ∈ t)
    (marked : IsConnected (W ∩ region t)) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (region t) O ∧ MapsTo F V V := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have su (i) (hi : i ∈ t) : i ⊆ U := fun _ h => sub (mem_iUnion₂.mpr ⟨i,ts hi,h⟩)
    by_cases other : (t.erase r).Nonempty
    · obtain ⟨L,hl,lr,N,hn,adj,con,touch,dis⟩ := prune tree.cp
        (fun i hi => (tree.cv i hi).isConnected (tree.ne i hi)) tree.no3 tree.ext ts ct rt other
      have et : t.erase L ⊆ t := Finset.erase_subset _ _
      have er : r ∈ t.erase L := Finset.mem_erase.mpr ⟨lr.symm,rt⟩
      have hp : p ∈ region (t.erase L) := mem_iUnion₂.mpr ⟨r,er,pr⟩
      have vb := tree.cv N (ts (et hn))
      rw [cover hl] at marked
      obtain ⟨keep,center⟩ := leaf_center (tree.cp _ (ts hl)).isClosed
        (tree.compact (et.trans ts)).isClosed vb cw vw adj
        (fun _ w => mem_iUnion₂.mpr ⟨N,hn,w⟩) touch marked ⟨pw,hp⟩
      obtain ⟨G,a,fg,mg,ag⟩ := ih _ (Finset.erase_ssubset hl) (et.trans ts) con er keep
      have inside : region (t.erase L) ⊆ G ⁻¹' O := mg
      rw [cover hn] at inside
      have cb : IsClosed (region ((t.erase L).erase N)) :=
        (tree.compact ((Finset.erase_subset _ _).trans (et.trans ts))).isClosed
      obtain ⟨F,b,ff,mf,af⟩ := place_leaf (tree.cp _ (ts hl)) (tree.cv _ (ts hl))
        vb cb dis op (su _ hl) (ov.preimage G.continuous) inside protect mark
        (space _ (ts hl)) center
      refine ⟨F.trans G,b.trans a,fun _ hx => (congrArg G (ff hx)).trans (fg hx),?_,
        fun _ m => ag (af m)⟩
      rw [cover hl,cover hn]
      exact mf
    have eq : region t = r := by
      rw [cover rt]
      apply union_eq_self_of_subset_right
      intro x hx
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp hx
      exact (other ⟨i,hi⟩).elim
    rw [eq]
    obtain ⟨F,a,f,m,v⟩ := contract (tree.cp _ (ts rt)) (tree.cv _ (ts rt)) pr op (su _ rt) ov pv
    exact ⟨F,a,f,m,v _ protect (mark pw)⟩

theorem Tree.engulf (tree : Tree s)
    (kw : IsCompact W) (vw : Convex ℝ W) (pw : p ∈ W) (ws : W ⊆ region s)
    (protect : Convex ℝ V) (mark : W ⊆ V)
    (space : ∀ L ∈ s, (L ∩ closure V).Nonempty → (L ∩ W).Nonempty)
    (op : IsOpen U) (sub : region s ⊆ U) (ov : IsOpen O) (pv : p ∈ O) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (region s) O ∧ MapsTo F V V := by
  obtain ⟨r,hr,pr⟩ := mem_iUnion₂.mp (ws pw)
  apply tree.shrink kw.isClosed vw pw protect mark space op sub ov pv pr s
    (Finset.Subset.refl _) tree.conn hr
  rw [inter_eq_self_of_subset_left ws]
  exact vw.isConnected ⟨p,pw⟩

theorem Tree.protected (tree : Tree s)
    (kw : IsCompact W) (vw : Convex ℝ W) (oo : IsOpen O) (inside : W ⊆ O) :
    ∃ V, IsOpen V ∧ Convex ℝ V ∧ W ⊆ V ∧ V ⊆ O ∧
      ∀ L ∈ s, (L ∩ closure V).Nonempty → (L ∩ W).Nonempty := by
  let t := s.filter fun L => ¬ (L ∩ W).Nonempty
  have a : W ⊆ O \ region t := by
    refine fun x m => ⟨inside m,?_⟩
    intro e
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp e
    exact (Finset.mem_filter.mp hi).2 ⟨x,hx,m⟩
  obtain ⟨r,pos,f⟩ := kw.exists_cthickening_subset_open
    (oo.sdiff (tree.compact (Finset.filter_subset _ _)).isClosed) a
  refine ⟨thickening r W,isOpen_thickening,vw.thickening _,self_subset_thickening pos _,
    fun _ m => (f (thickening_subset_cthickening _ _ m)).1,?_⟩
  rintro L m ⟨x,mx,z⟩
  by_contra n
  exact (f (closure_thickening_subset_cthickening _ _ z)).2
    (mem_iUnion₂.mpr ⟨L,Finset.mem_filter.mpr ⟨m,n⟩,mx⟩)

theorem Tree.simple (tree : Tree s) (hp : p ∈ region s) (op : IsOpen U)
    (sub : region s ⊆ U) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (region s) V := by
  obtain ⟨T,_,c,m,_,w⟩ := tree.protected isCompact_singleton (convex_singleton p)
    ov (singleton_subset_iff.mpr pv)
  obtain ⟨F,a,e,g,_⟩ := tree.engulf isCompact_singleton (convex_singleton p) rfl
    (singleton_subset_iff.mpr hp) c m w op sub ov pv
  exact ⟨F,a,e,g⟩

def Germ (G : Z ≃ₜ Z) (x : Z) : Prop := (G : Z → Z) =ᶠ[𝓝 x] id

theorem Germ.here {G : Z ≃ₜ Z} {x : Z} (n : Germ G x) : G x = x := n.eq_of_nhds

theorem Germ.inverse {G : Z ≃ₜ Z} {x : Z} (n : Germ G x) : Germ G.symm x :=
  (show ∀ᶠ y in 𝓝 x, G y = y from n).mono fun _ e => G.symm_apply_eq.mpr e.symm

theorem Germ.join {G H : Z ≃ₜ Z} {x : Z} (g : Germ G x) (h : Germ H x) :
    Germ (G.trans H) x := by
  filter_upwards [g,h] with y a b
  exact (congrArg H a).trans b

theorem tighter (k : IsCompact W) (o : IsOpen U) (sub : W ⊆ U) :
    ∃ A, IsOpen A ∧ W ⊆ A ∧ ∀ G : Z ≃ₜ Z, EqOn G id Aᶜ → ∀ x ∉ U, Germ G x := by
  obtain ⟨d,p,a⟩ := k.exists_cthickening_subset_open o sub
  refine ⟨thickening d W,isOpen_thickening,self_subset_thickening p _,?_⟩
  intro G g x n
  have off : x ∉ closure (thickening d W) := fun m => n (a (closure_thickening_subset_cthickening _ _ m))
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds off] with y h
  exact g (fun e => h (subset_closure e))

theorem compress_germs {K E : Set Z} {a : Z}
    (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a)
    (hp : p ∈ pathComponentIn Kᶜ a) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : Z ≃ₜ Z, PL.Made G ∧ (∀ x ∉ pathComponentIn Kᶜ a, Germ G x) ∧ MapsTo G E V := by
  obtain ⟨s,inside,out,k,v,n,t,c,d⟩ := PlaneHull.cell_tree cl ck ha bounded
    (cp.insert p) (insert_subset hp sub)
  have m : insert p E ⊆ region s := inside.trans interior_subset
  have tree : Tree s := ⟨k,v,n,t,c,d⟩
  obtain ⟨A,o,g,r⟩ := tighter (tree.compact (Finset.Subset.refl _))
    (cl.isOpen_compl.pathComponentIn a) out
  obtain ⟨G,w,e,h⟩ := tree.simple (m (mem_insert _ _)) o g ov pv
  exact ⟨G,w,r G e,fun _ x => h (m (Or.inr x))⟩

theorem compress {K E : Set Z} {a : Z}
    (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a)
    (hp : p ∈ pathComponentIn Kᶜ a) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : Z ≃ₜ Z, PL.Made G ∧ EqOn G id (pathComponentIn Kᶜ a)ᶜ ∧ MapsTo G E V := by
  obtain ⟨G,g,e,m⟩ := compress_germs cl ck ha bounded cp sub hp ov pv
  exact ⟨G,g,fun _ h => (e _ h).here,m⟩

/-- Send the part in the tree into a good neighborhood. All exits of
the tracked set are in the convex mark, even if there are infinitely many. -/
theorem Tree.exits {Y : Set Z} (tree : Tree s)
    (kw : IsCompact W) (vw : Convex ℝ W) (pw : p ∈ W) (ws : W ⊆ region s)
    (oy : IsClosed Y) (ex : Y ∩ frontier (region s) ⊆ W)
    (op : IsOpen U) (sub : region s ⊆ U)
    (ov : IsOpen O) (ok : W ⊆ O) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ (∀ x ∉ U, Germ H x) ∧
      ∀ y ∈ Y, H y ∈ O ∨ (y ∉ region s ∧ Germ H y) := by
  obtain ⟨V,v,c,w,u,h⟩ := tree.protected kw vw ov ok
  let B := U ∩ (Yᶜ ∪ interior (region s) ∪ V)
  have bo : IsOpen B := op.inter ((oy.isOpen_compl.union isOpen_interior).union v)
  have sb : region s ⊆ B := by
    intro x mx
    refine ⟨sub mx,?_⟩
    by_cases y : x ∈ Y
    · by_cases i : x ∈ interior (region s)
      · exact Or.inl (Or.inr i)
      exact Or.inr (w (ex ⟨y,subset_closure mx,i⟩))
    exact Or.inl (Or.inl y)
  obtain ⟨A,o,q,t⟩ := tighter (tree.compact (Finset.Subset.refl _)) bo sb
  obtain ⟨H,a,e,m,k⟩ := tree.engulf kw vw pw ws c w h o q ov (ok pw)
  refine ⟨H,a,fun _ x => t H e _ (fun b => x b.1),?_⟩
  intro y my
  by_cases d : y ∈ region s
  · exact Or.inl (m d)
  by_cases q : y ∈ B
  · rcases q.2 with (n|i)|z
    · exact (n my).elim
    · exact (d (interior_subset i)).elim
    exact Or.inl (u (k z))
  exact Or.inr ⟨d,t H e y q⟩

end
end Tame.Engulf
end

/-! ## Intrexagon.MarkedGrid -/
section

/-!
# Keeping one square convex when passing to a grid
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

open PlaneHull PlaneEngulf
open scoped Classical

def tiles (d : ℝ) (K : Set Z) : Set Z := {x | ∃ i, x ∈ cell d i ∧ (cell d i ∩ K).Nonempty}

variable {d ρ : ℝ} {K B W O : Set Z} {p : Z} {x y : Z}

/-- Same coordinate calculation as the grid bound in PlaneGridCover. -/
theorem mesh {i : ℤ × ℤ} (hx : x ∈ cell d i) (hy : y ∈ cell d i) : dist x y ≤ d := by
  have small {a b c : ℝ} (u : a ∈ Icc c (c+d)) (v : b ∈ Icc c (c+d)) : dist a b ≤ d := by
    rw [Real.dist_eq,abs_le]
    obtain ⟨s,t⟩ := u
    obtain ⟨l,h⟩ := v
    constructor <;> linarith
  rw [Prod.dist_eq]
  exact max_le (small hx.1 hy.1) (small hx.2 hy.2)

theorem tiles_cover (pos : 0 < d) (K : Set Z) : K ⊆ tiles d K := by
  intro x m
  obtain ⟨i,k⟩ := cell_cover pos x
  exact ⟨i,k,x,k,m⟩

theorem tiles_near (l : d < ρ) (K : Set Z) : tiles d K ⊆ thickening ρ K := by
  rintro _ ⟨i,m,y,n,h⟩
  exact mem_thickening_iff.mpr ⟨y,h,(mesh m n).trans_lt l⟩

theorem tiles_finite (pos : 0 < d) (cp : IsCompact K) :
    ∃ s : Finset (ℤ × ℤ), tiles d K = ⋃ i ∈ s, cell d i := by
  have v := grid_finite pos cp
  refine ⟨v.toFinset,?_⟩
  ext x
  constructor
  · rintro ⟨i,m,n⟩
    exact mem_iUnion₂.mpr ⟨i,v.mem_toFinset.mpr n,m⟩
  intro m
  obtain ⟨i,h,b⟩ := mem_iUnion₂.mp m
  exact ⟨i,b,v.mem_toFinset.mp h⟩

theorem tiles_compact (pos : 0 < d) (cp : IsCompact K) : IsCompact (tiles d K) := by
  obtain ⟨s,e⟩ := tiles_finite pos cp
  rw [e]
  exact s.isCompact_biUnion fun i _ => cell_compact d i

theorem tiles_connected (pos : 0 < d) (ct : IsConnected K) : IsConnected (tiles d K) := by
  obtain ⟨a,ha⟩ := ct.nonempty
  have ca := tiles_cover pos K
  refine ⟨⟨a,ca ha⟩,isPreconnected_of_forall a ?_⟩
  rintro x ⟨i,hx,hit⟩
  have cv : Convex ℝ (cell d i) := (convex_Icc _ _).prod (convex_Icc _ _)
  exact ⟨cell d i ∪ K,union_subset (fun _ m => ⟨i,m,hit⟩) ca,Or.inr ha,Or.inl hx,
    ((cv.isConnected ⟨x,hx⟩).union hit ct).2⟩

theorem convex_of_mixed (ct : IsConnected K)
    (mix : ∀ x ∈ K, ∀ y ∈ K, (x.1,y.2) ∈ K) : Convex ℝ K := by
  have e : K = (Prod.fst '' K) ×ˢ (Prod.snd '' K) := by
    ext x
    refine ⟨fun m => ⟨⟨x,m,rfl⟩,⟨x,m,rfl⟩⟩,?_⟩
    rintro ⟨⟨u,m,a⟩,⟨v,n,b⟩⟩
    exact (Prod.ext a b : (u.1,v.2) = x) ▸ mix u m v n
  have k := (ct.2.image _ continuous_fst.continuousOn).convex
  have j := (ct.2.image _ continuous_snd.continuousOn).convex
  rw [e]
  exact k.prod j

theorem tiles_square (pos : 0 < d) (p : Z) (nn : 0 ≤ ρ) :
    Convex ℝ (tiles d (closedBall p ρ)) := by
  apply convex_of_mixed (tiles_connected pos ((convex_closedBall _ _).isConnected
    ⟨p,mem_closedBall_self nn⟩))
  rintro x ⟨i,hx,u,a,b⟩ y ⟨j,hy,v,c,g⟩
  refine ⟨(i.1,j.2),⟨hx.1,hy.2⟩,(u.1,v.2),⟨a.1,c.2⟩,?_⟩
  rw [mem_closedBall,Prod.dist_eq,max_le_iff] at b g ⊢
  exact ⟨b.1,g.2⟩

theorem tiles_union (d : ℝ) (K B : Set Z) : tiles d (K ∪ B) = tiles d K ∪ tiles d B := by
  ext x
  constructor
  · rintro ⟨i,m,y,n,a|a⟩
    · exact Or.inl ⟨i,m,y,n,a⟩
    exact Or.inr ⟨i,m,y,n,a⟩
  rintro (⟨i,m,y,n,a⟩|⟨i,m,y,n,a⟩)
  · exact ⟨i,m,y,n,Or.inl a⟩
  exact ⟨i,m,y,n,Or.inr a⟩

theorem tile_tree {D : Set Z} (pos : 0 < d) (k : IsCompact K) (c : IsConnected K)
    (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (sub : tiles d K ⊆ D) :
    ∃ s, Tree s ∧ tiles d K ⊆ region s ∧ region s ⊆ D ∧ frontier (region s) ⊆ tiles d K := by
  obtain ⟨q,m⟩ := out.nonempty
  have cl := (tiles_compact pos k).isClosed
  have g := fill_subset cl sub out m
  have c0 := fill_connected cl (tiles_connected pos c) q
  have e := exterior_connected (fun z => m (sub z) : q ∉ tiles d K)
  have cp : IsCompact (fill (tiles d K) q) :=
    isCompact_iff_isClosed_bounded.mpr ⟨fill_closed cl q,bd.subset g⟩
  obtain ⟨t,eq⟩ := tiles_finite pos k
  obtain ⟨j,y⟩ := fill_cells pos t q (by rwa [← eq])
  obtain ⟨s,r,a,b,n,l⟩ := plane_columns pos j
  have h : region s = fill (tiles d K) q := r.trans (y.symm.trans (by rw [eq]))
  refine ⟨s,⟨a,b,n,l,by rwa [h],by rwa [h]⟩,by rw [h]; exact subset_fill _ _,
    by rwa [h],?_⟩
  rw [h,fill,frontier_compl]
  exact (frontier_reached cl.isOpen_compl q).trans (by rw [compl_compl])

theorem evacuate_germs {Y D : Set Z} (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ)
    (op : IsOpen D) (k : IsCompact B) (c : IsConnected B) (sub : B ⊆ D)
    (pos : 0 < ρ) (touch : (B ∩ closedBall p ρ).Nonempty)
    (oo : IsOpen O) (good : closedBall p ρ ⊆ D ∩ O)
    (cl : IsClosed Y) (ex : Y ∩ frontier B ⊆ ball p ρ) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ (∀ x ∉ D, Germ H x) ∧
      ∀ y ∈ Y, H y ∈ O ∨ (y ∉ B ∧ Germ H y) := by
  let V := D ∩ (Yᶜ ∪ interior B ∪ ball p ρ)
  have v : IsOpen V := op.inter ((cl.isOpen_compl.union isOpen_interior).union isOpen_ball)
  have inc : B ⊆ V := by
    intro x m
    refine ⟨sub m,?_⟩
    by_cases y : x ∈ Y
    · by_cases i : x ∈ interior B
      · exact Or.inl (Or.inr i)
      exact Or.inr (ex ⟨y,subset_closure m,i⟩)
    exact Or.inl (Or.inl y)
  let W := closedBall p ρ
  have kw : IsCompact W := isCompact_closedBall _ _
  obtain ⟨a,ap,small⟩ := k.exists_thickening_subset_open v inc
  obtain ⟨b,bp,keep⟩ := kw.exists_thickening_subset_open (op.inter oo) good
  obtain ⟨d,dp,g⟩ := exists_between (lt_min ap bp)
  have old := (tiles_near (lt_min_iff.mp g).1 B).trans small
  have new := (tiles_near (lt_min_iff.mp g).2 W).trans keep
  have full : tiles d (B ∪ W) ⊆ D := by
    rw [tiles_union]
    exact union_subset (fun _ e => (old e).1) (fun _ e => (new e).1)
  have pw := mem_closedBall_self (x := p) pos.le
  have cw := (convex_closedBall p ρ).isConnected ⟨p,pw⟩
  obtain ⟨s,t,i,u,z⟩ := tile_tree dp (k.union kw) (c.union touch cw) bd out full
  rw [tiles_union] at i z
  have tree : B ⊆ region s := (tiles_cover dp B).trans (subset_union_left.trans i)
  have cover := tiles_cover dp W
  have cut : Y ∩ frontier (region s) ⊆ tiles d W := by
    rintro x ⟨y,f⟩
    rcases z f with a|a
    · rcases (old a).2 with (n|b)|w
      · exact (n y).elim
      · exact (f.2 (interior_mono tree b)).elim
      exact cover (ball_subset_closedBall w)
    exact a
  obtain ⟨H,a,g,w⟩ := t.exits (tiles_compact dp kw) (tiles_square dp p pos.le) (cover pw)
    (subset_union_right.trans i) cl cut op u oo (fun _ m => (new m).2)
  exact ⟨H,a,g,fun _ y => (w _ y).imp_right (fun b => ⟨fun e => b.1 (tree e),b.2⟩)⟩

theorem evacuate {Y D : Set Z} (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ)
    (op : IsOpen D) (k : IsCompact B) (c : IsConnected B) (sub : B ⊆ D)
    (pos : 0 < ρ) (touch : (B ∩ closedBall p ρ).Nonempty)
    (oo : IsOpen O) (good : closedBall p ρ ⊆ D ∩ O)
    (cl : IsClosed Y) (ex : Y ∩ frontier B ⊆ ball p ρ) (safe : Y \ B ⊆ O) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ EqOn H id Dᶜ ∧ MapsTo H Y O := by
  obtain ⟨H,a,g,e⟩ := evacuate_germs bd out op k c sub pos touch oo good cl ex
  refine ⟨H,a,fun _ t => (g _ t).here,?_⟩
  intro y m
  rcases e _ m with w|⟨n,r⟩
  · exact w
  rw [r.here]
  exact safe ⟨m,n⟩

end
end Tame.Engulf
end

/-! ## Intrexagon.SquareEscape -/
section

/-!
# Connectedness of the exterior of an open square
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {p : Z} {r : ℝ}

theorem square_exterior (p : Z) (hr : 0 < r) : IsConnected (ball p r)ᶜ := by
  let a := p.1+r
  let b := p.2+r
  have da : r ≤ dist a p.1 := by simp [a,abs_of_pos hr]
  have db : r ≤ dist b p.2 := by simp [b,abs_of_pos hr]
  have v (s : ℝ) : IsConnected (range (fun z : ℝ => (s,z))) :=
    isConnected_range (continuous_const.prodMk continuous_id)
  have h (s : ℝ) : IsConnected (range (fun z : ℝ => (z,s))) :=
    isConnected_range (continuous_id.prodMk continuous_const)
  have sv (s : ℝ) (m : r ≤ dist s p.1) : range (fun z : ℝ => (s,z)) ⊆ (ball p r)ᶜ := by
    rintro _ ⟨z,rfl⟩
    rw [mem_compl_iff,mem_ball,Prod.dist_eq,not_lt]
    exact m.trans (le_max_left _ _)
  have sh (s : ℝ) (m : r ≤ dist s p.2) : range (fun z : ℝ => (z,s)) ⊆ (ball p r)ᶜ := by
    rintro _ ⟨z,rfl⟩
    rw [mem_compl_iff,mem_ball,Prod.dist_eq,not_lt]
    exact m.trans (le_max_right _ _)
  refine ⟨⟨(a,b),sv a da ⟨b,rfl⟩⟩,isPreconnected_of_forall (a,b) ?_⟩
  intro x hx
  rw [mem_compl_iff,mem_ball,Prod.dist_eq,not_lt,le_max_iff] at hx
  rcases hx with l|l
  · refine ⟨_,union_subset (sv x.1 l) (sh b db),Or.inr ⟨a,rfl⟩,Or.inl ⟨x.2,rfl⟩,?_⟩
    apply IsConnected.isPreconnected
    refine (v x.1).union ?_ (h b)
    exact ⟨(x.1,b),⟨b,rfl⟩,⟨x.1,rfl⟩⟩
  refine ⟨_,union_subset (sv a da) (sh x.2 l),Or.inl ⟨b,rfl⟩,Or.inr ⟨x.1,rfl⟩,?_⟩
  apply IsConnected.isPreconnected
  refine (v a).union ?_ (h x.2)
  exact ⟨(a,x.2),⟨x.2,rfl⟩,⟨a,rfl⟩⟩

theorem small_square {E : Set Z} (k : ∃ v ∈ E, v ≠ p) (hr : 0 < r) :
    ∃ d ∈ Ioo 0 r, (E ∩ (ball p d)ᶜ).Nonempty := by
  obtain ⟨v,m,n⟩ := k
  obtain ⟨d,pos,g⟩ := exists_between (lt_min hr (dist_pos.mpr n))
  exact ⟨d,⟨pos,(lt_min_iff.mp g).1⟩,v,m,fun q => (lt_min_iff.mp g).2.not_ge (mem_ball.mp q).le⟩

end
end Tame.Engulf
end

/-! ## Intrexagon.TailGate -/
section

/-!
# Small crossings of a path with just one visit lie in one open component
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

open Engulf
variable {X E D : Set Z} {u : Z} {d : ℝ}

theorem SoleTip.compact (t : SoleTip X u) : IsCompact X := by
  obtain ⟨g,x,b,y,_,_,c,rfl,_⟩ := t
  exact isCompact_Icc.image_of_continuousOn c

theorem SoleTip.connected (t : SoleTip X u) : IsPreconnected X := by
  obtain ⟨g,x,b,y,_,_,c,rfl,_⟩ := t
  exact isPreconnected_Icc.image _ c

theorem SoleTip.mem (t : SoleTip X u) : u ∈ X := by
  obtain ⟨g,x,b,y,lt,e,_,rfl,gb,_⟩ := t
  exact ⟨b,e.elim (fun z => z ▸ left_mem_Icc.mpr lt.le)
    (fun z => z ▸ right_mem_Icc.mpr lt.le),gb⟩

theorem SoleTip.tail (t : SoleTip X u) (o : D ∈ 𝓝 u) :
    ∃ w > 0, ∃ S, IsPathConnected S ∧ S ⊆ X ∧ S ⊆ D \ {u} ∧
      ∀ v ∈ X, dist v u < w → v ≠ u → v ∈ S := by
  obtain ⟨g,x,b,y,lt,e,c,rfl,gb,z⟩ := t
  have mb : b ∈ Icc x y := by rcases e with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  have a : ∀ᶠ i in 𝓝[Icc x y] b, g i ∈ D :=
    (c b mb).eventually (eventually_mem_set.mpr (gb.symm ▸ o))
  obtain ⟨l,r,lr,sub,m,w⟩ := window lt mb a
  have b0 := mem_of_mem_nhdsWithin mb m
  have pc : IsPathConnected (Icc l r \ {b}) := by
    rcases e with rfl|rfl
    · have h := b0.1.antisymm (sub (left_mem_Icc.mpr lr.le)).1
      rw [← h,Icc_sdiff_left]
      exact (convex_Ioc l r).isPathConnected (nonempty_Ioc.mpr lr)
    have h := b0.2.antisymm (sub (right_mem_Icc.mpr lr.le)).2
    rw [h,Icc_sdiff_right]
    exact (convex_Ico l r).isPathConnected (nonempty_Ico.mpr lr)
  obtain ⟨ρ,pos,q⟩ := localize (v := u) (p := fun j => j ∈ Icc l r)
    isCompact_Icc c (fun i mi a => by rw [z i mi a]; exact m)
  refine ⟨ρ,pos,_,pc.image' (c.mono (sdiff_subset.trans sub)),image_mono (sdiff_subset.trans sub),?_,?_⟩
  · rintro _ ⟨i,⟨mi,ne⟩,rfl⟩
    exact ⟨w i mi,fun h => ne (z i (sub mi) h)⟩
  rintro _ ⟨i,mi,rfl⟩ l n
  exact ⟨i,⟨q i mi l,fun e => n ((congrArg g (show i = b from e)).trans gb)⟩,rfl⟩

theorem SoleTip.gate (t : SoleTip X u) (meet : E ∩ X ⊆ {u}) (pd : 0 < d) :
    ∃ r ∈ Ioo 0 d, ∃ p ∈ X ∩ sphere u r, p ∉ E ∪ (ball u d)ᶜ ∧
      X ∩ sphere u r ⊆ pathComponentIn (E ∪ (ball u d)ᶜ)ᶜ p := by
  obtain ⟨w,pw,S,c,a,b,k⟩ := t.tail (ball_mem_nhds u pd)
  obtain ⟨v,m⟩ := c.nonempty
  have n : v ≠ u := (b m).2
  obtain ⟨r,pr,l⟩ := exists_between (lt_min (lt_min pd pw) (dist_pos.mpr n))
  obtain ⟨p,z,h⟩ := t.connected.intermediate_value t.mem (a m)
    (continuous_id.dist (continuous_const (y := u))).continuousOn
    (show r ∈ Icc (dist u u) (dist v u) from ⟨by rw [dist_self]; exact pr.le,(lt_min_iff.mp l).2.le⟩)
  have y : dist p u = r := h
  have sub : X ∩ sphere u r ⊆ S := fun x mx =>
    k x mx.1 ((mem_sphere.mp mx.2).trans_lt ((lt_min_iff.mp (lt_min_iff.mp l).1).2))
      (dist_pos.mp (pr.trans_eq (mem_sphere.mp mx.2).symm))
  have inc : S ⊆ (E ∪ (ball u d)ᶜ)ᶜ := by
    intro x mx
    rintro (e|q)
    · exact (b mx).2 (meet ⟨e,a mx⟩)
    exact q (b mx).1
  have p0 : p ∈ X ∩ sphere u r := ⟨z,y⟩
  exact ⟨r,⟨pr,(lt_min_iff.mp (lt_min_iff.mp l).1).1⟩,p,p0,inc (sub p0),
    sub.trans (c.subset_pathComponentIn (sub p0) inc)⟩

end
end Tame.Tip
end

/-! ## Intrexagon.SeparateTip -/
section

/-!
# Move a planar continuum off a terminal path in an arbitrarily small square
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

open Engulf

variable {X E : Set Z} {u : Z} {d r ρ : ℝ} {F : Z ≃ₜ Z}

theorem cross_gate (t : SoleTip X u) (k : IsCompact E) (c : IsPreconnected E) (m : u ∈ E)
    (meet : E ∩ X ⊆ {u}) (pos : 0 < d) (out : (E ∩ (ball u d)ᶜ).Nonempty) :
    ∃ r ∈ Ioo 0 d, (X ∩ sphere u r).Nonempty ∧ ∃ (p : Z) (ρ : ℝ), 0 < ρ ∧ closedBall p ρ ⊆ ball u d ∩ Eᶜ ∧
      ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id (E ∪ (ball u d)ᶜ) ∧
        MapsTo F (X ∩ sphere u r) (ball p ρ) := by
  let K := E ∪ (ball u d)ᶜ
  have cl : IsClosed K := k.isClosed.union isOpen_ball.isClosed_compl
  have cc : IsConnected K := IsConnected.union out ⟨⟨u,m⟩,c⟩ (square_exterior _ pos)
  obtain ⟨r,r0,p,hp,n,s⟩ := t.gate meet pos
  have i : Kᶜ ⊆ ball u d := fun _ x => not_not.mp fun z => x (Or.inr z)
  have b : Bornology.IsBounded (pathComponentIn Kᶜ p) :=
    isBounded_ball.subset (pathComponentIn_subset.trans i)
  obtain ⟨ρ,pr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (cl.isOpen_compl.mem_nhds n)
  obtain ⟨F,a,g,f⟩ := compress cl cc n b (t.compact.inter_right isClosed_sphere) s
    (mem_pathComponentIn_self n) isOpen_ball (mem_ball_self pr)
  exact ⟨r,r0,⟨p,hp⟩,p,ρ,pr,fun _ z => ⟨i (inc z),fun e => inc z (Or.inl e)⟩,
    F,a,fun _ x => g (fun y => pathComponentIn_subset y x),f⟩

theorem along_gate (t : SoleTip X u) (k : IsCompact E)
    (meet : E ∩ X ⊆ {u}) (pos : 0 < d) (rd : r ∈ Ioo 0 d) {p : Z} (pr : 0 < ρ)
    (sq : closedBall p ρ ⊆ ball u d ∩ Eᶜ) (fix : EqOn F id (E ∪ (ball u d)ᶜ))
    (g : MapsTo F (X ∩ sphere u r) (ball p ρ)) (non : (X ∩ sphere u r).Nonempty) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ EqOn H id (ball u d)ᶜ ∧ MapsTo H (F '' X) Eᶜ := by
  let B := F '' closedBall u r
  have kb : IsCompact B := (isCompact_closedBall _ _).image F.continuous
  have cb : IsConnected B := ((convex_closedBall _ _).isConnected
    ⟨u,mem_closedBall_self rd.1.le⟩).image F F.continuous.continuousOn
  have sub : B ⊆ ball u d := by
    rintro _ ⟨x,a,rfl⟩
    by_contra n
    have y : F x = x := F.injective (fix (Or.inr n))
    rw [y] at n
    exact n (closedBall_subset_ball rd.2 a)
  obtain ⟨x,hx⟩ := non
  have touch : (B ∩ closedBall p ρ).Nonempty :=
    ⟨F x,⟨x,sphere_subset_closedBall hx.2,rfl⟩,ball_subset_closedBall (g hx)⟩
  apply evacuate isBounded_ball (square_exterior u pos) isOpen_ball kb cb sub pr touch
    k.isClosed.isOpen_compl sq (t.compact.image F.continuous).isClosed
  · change F '' X ∩ frontier (F '' closedBall u r) ⊆ _
    rw [← F.image_frontier]
    rintro _ ⟨⟨i,mi,rfl⟩,⟨j,mj,z⟩⟩
    obtain rfl := F.injective z
    exact g ⟨mi,frontier_closedBall_subset_sphere mj⟩
  rintro _ ⟨⟨i,mi,rfl⟩,n⟩ e
  have z : F i = i := F.injective (fix (Or.inl e))
  have eq : i = u := meet ⟨z ▸ e,mi⟩
  exact n ⟨u,mem_closedBall_self rd.1.le,by rw [eq]⟩

theorem separate : PlanarSeparation := by
  intro u E X k c m more t meet δ pos
  obtain ⟨d,h,out⟩ := small_square more pos
  obtain ⟨r,rd,non,p,ρ,pr,sq,F,a,f,g⟩ := cross_gate t k c m meet h.1 out
  obtain ⟨H,b,w,e⟩ := along_gate t k meet h.1 rd pr sq f g non
  refine ⟨(F.trans H).symm,(a.trans b).symm,?_,?_⟩
  · intro v y
    have n : v ∈ (ball u d)ᶜ := fun z => (mem_ball.mp z).not_ge (h.2.le.trans y)
    exact (F.trans H).symm_apply_eq.mpr ((congrArg H (f (Or.inr n))).trans (w n)).symm
  intro v mv hit
  have q := e (mem_image_of_mem F hit)
  exact q (show (F.trans H) ((F.trans H).symm v) ∈ E from
    by rw [Homeomorph.apply_symm_apply]; exact mv)

theorem repaired : TipRepair := repair_of_planar separate

end
end Tame.Tip
end

/-! ## Intrexagon.DisjointRepairs -/
section

/-!
# Combining the two repairs in disjoint cylinders
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}
  {M : Strip ≃ₜ Strip}
variable {a d ρ : ℝ} {N : Strip ≃ₜ Strip}

theorem Site.fix (h : Site f A b C P Q F) (o : WholeBefore f P Q) :
    LocalMotion f b P Q F :=
  local_reduce (assemble (one_band (cylinder separate))) h o

structure DiskOrder (f : ℝ → Strip) (P Q : Set ℝ) (u : Z) (ρ : ℝ)
    (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  small : Stack.Small M ρ
  stop : ∀ x : Strip, ρ ≤ dist x.2 u → M x = x
  order : WholeBefore (M ∘ f) (trim f P u ρ) (trim f Q u ρ)

theorem Junction.shrink (h : Junction f A C P Q b d)
    (p : 0 < ρ) (s : ρ < dist (f d).2 (f b).2) :
    ∃ M, DiskOrder f P Q (f b).2 ρ M := by
  obtain ⟨U,V,y,e,a,c⟩ := h.restrict p s
  obtain ⟨M,m,q,_,w,k⟩ := y.fix e ρ p
  rw [a,c] at k
  exact ⟨M,m,q,w,k⟩

theorem DiskOrder.stays (h : DiskOrder f P Q u ρ M) (x : Strip) :
    dist (M x).2 u < ρ ↔ dist x.2 u < ρ := by
  constructor
  · intro a
    by_contra! n
    rw [h.stop x n] at a
    exact n.not_gt a
  intro a
  by_contra! n
  have e := M.injective (h.stop _ n)
  rw [e] at n
  exact n.not_gt a

theorem both_disks {v : Z} (l : ρ+ρ ≤ dist u v)
    (m : DiskOrder f P Q u ρ M) (n : DiskOrder f P Q v ρ N)
    (o : ∀ i ∈ P, ∀ j ∈ Q, (f i).2 = (f j).2 →
      ρ ≤ dist (f i).2 u → ρ ≤ dist (f i).2 v → (f i).1 ≤ (f j).1) :
    WholeBefore (M.trans N ∘ f) P Q := by
  have sep (z : Z) (h : dist z u < ρ) : ρ ≤ dist z v :=
    le_of_not_gt fun g => (l.trans (dist_triangle_left _ _ z)).not_gt (add_lt_add h g)
  intro i mi j mj eq
  change (N (M (f i))).2 = (N (M (f j))).2 at eq
  change (N (M (f i))).1 ≤ (N (M (f j))).1
  by_cases a : dist (N (M (f i))).2 v < ρ
  · have r (x : Strip) (h : dist (N (M x)).2 v < ρ) :
        M x = x ∧ dist x.2 v < ρ := by
      have g := (n.stays _).mp h
      have e := m.stop x (le_of_not_gt fun a => g.not_ge (sep _ ((m.stays _).mpr a)))
      exact ⟨e,e ▸ g⟩
    obtain ⟨x,xi⟩ := r _ a
    obtain ⟨y,yj⟩ := r (f j) (eq ▸ a)
    rw [x,y] at eq ⊢
    exact n.order _ ⟨mi,xi.le⟩ _ ⟨mj,yj.le⟩ eq
  have far := le_of_not_gt a
  have far' : ρ ≤ dist (N (M (f j))).2 v := eq ▸ far
  rw [N.injective (n.stop _ far),N.injective (n.stop _ far')] at eq ⊢
  rcases lt_or_ge (dist (M (f i)).2 u) ρ with y|y
  · have w : dist (M (f j)).2 u < ρ := eq ▸ y
    exact m.order i ⟨mi,((m.stays _).mp y).le⟩ j ⟨mj,((m.stays _).mp w).le⟩ eq
  have z : ρ ≤ dist (M (f j)).2 u := eq ▸ y
  rw [N.injective (n.stop _ far)] at far
  rw [M.injective (m.stop _ y),M.injective (m.stop _ z)] at eq ⊢
  exact o i mi j mj eq (M.injective (m.stop _ y) ▸ y) (M.injective (m.stop _ y) ▸ far)

def CloseRanks (f : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ WholeBefore (M ∘ f) P Q

theorem Junction.repair (h : Junction f A C P Q b d) (k : Junction f A C P Q d b)
    (s : (f b).2 ≠ (f d).2) : CloseRanks f P Q := by
  intro δ pos
  let ρ := min (δ/2) (dist (f b).2 (f d).2 / 2)
  have p : 0 < ρ := lt_min (half_pos pos) (half_pos (dist_pos.mpr s))
  have r : ρ ≤ δ/2 := min_le_left _ _
  have l : ρ+ρ ≤ dist (f b).2 (f d).2 := by
    have g : ρ ≤ dist (f b).2 (f d).2 / 2 := min_le_right _ _
    linarith
  have t : ρ < dist (f b).2 (f d).2 := (lt_add_of_pos_left _ p).trans_le l
  obtain ⟨M,m⟩ := h.shrink p (by rwa [dist_comm])
  obtain ⟨N,n⟩ := k.shrink p t
  refine ⟨M.trans N,m.approx.trans n.approx,
    small_pair (fun x => (m.small x).trans_le r) (fun x => (n.small x).trans_le r),
    both_disks l m n ?_⟩
  intro i mi j mj eq y z
  have a : (f i).2 ≠ (f b).2 := dist_pos.mp (p.trans_le y)
  have b' : (f i).2 ≠ (f d).2 := dist_pos.mp (p.trans_le z)
  exact h.ord i ⟨mi,fun e => a (by rw [e]),fun e => b' (by rw [e])⟩ j
    ⟨mj,fun e => a (by rw [eq,e]),fun e => b' (by rw [eq,e])⟩ eq

end
end Tame.Tip
end

/-! ## Intrexagon.DoubleSite -/
section

/-!
# Two shared endpoints and open rank comparisons
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r δ : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {u : Z} {M : Strip ≃ₜ Strip}
variable {a d : ℝ} {N : Strip ≃ₜ Strip}

def Edges (P : Set ℝ) (b d : ℝ) :=
  ∀ i ∈ P, ∃ a c, a < c ∧ Icc a c ⊆ P ∧ Icc a c ∈ 𝓝[P] i ∧
    (i = b → a = b ∨ c = b) ∧ (i = d → a = d ∨ c = d)

theorem Edges.swap (e : Edges P b d) : Edges P d b := by
  intro i m
  obtain ⟨x,y,l,s,n,u,v⟩ := e i m
  exact ⟨x,y,l,s,n,v,u⟩

theorem Edges.windows (e : Edges P b d) : Windows f P b := by
  intro i m _
  obtain ⟨x,y,l,s,n,u,_⟩ := e i m
  exact ⟨x,y,l,s,n,u⟩

structure DoubleSite (f : ℝ → Strip) (A C : ℝ) (P Q : Set ℝ) (b d : ℝ) : Prop where
  cut : b ∈ Ioo A C
  cut' : d ∈ Ioo A C
  ne : b ≠ d
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  cp : IsCompact P
  cq : IsCompact Q
  both : b ∈ P ∩ Q
  both' : d ∈ P ∩ Q
  p : Edges P b d
  q : Edges Q b d
  meet : ∀ i ∈ P, i ∈ Q → i = b ∨ i = d
  cover : Icc A C ⊆ P ∪ Q
  ord : WholeBefore f (Omit P b d) (Omit Q b d)

theorem DoubleSite.junction (h : DoubleSite f A C P Q b d) : Junction f A C P Q b d :=
  ⟨h.cut,h.tk,h.thin,h.cp,h.cq,h.both,⟨h.p.windows,h.q.windows⟩,h.meet,h.cover,h.ord⟩

theorem omit_swap (D : Set ℝ) (b d : ℝ) : Omit D b d = Omit D d b := by
  ext i
  simp only [Omit,mem_ofPred_eq,and_comm]

theorem DoubleSite.swap (h : DoubleSite f A C P Q b d) : DoubleSite f A C P Q d b :=
  ⟨h.cut',h.cut,h.ne.symm,h.tk,h.thin,h.cp,h.cq,h.both',h.both,h.p.swap,h.q.swap,
    fun _ p q => (h.meet _ p q).symm,h.cover,by rw [omit_swap P,omit_swap Q]; exact h.ord⟩

theorem DoubleSite.invert (h : DoubleSite f A C P Q b d) : DoubleSite (-f) A C Q P b d := by
  have g := h.tk.mapped turn
  refine ⟨h.cut,h.cut',h.ne,⟨g.comp,g.cont,g.inj,g.last,g.first⟩,?_,h.cq,h.cp,
    And.symm h.both,And.symm h.both',h.q,h.p,fun _ q p => h.meet _ p q,
    fun _ m => (h.cover m).symm,reverse_order h.ord⟩
  intro v i mi j mj ij ei ej
  obtain ⟨w,mw,a⟩ := h.thin (-v) _ mi _ mj ij
    (by rw [← ei]; exact (neg_neg _).symm) (by rw [← ej]; exact (neg_neg _).symm)
  exact ⟨w,mw,fun t => a (by rw [← t]; exact (neg_neg _).symm)⟩

theorem DoubleSite.move (h : DoubleSite f A C P Q b d)
    (t : ∀ v, Thin (M ∘ f) (Icc A C) v)
    (o : WholeBefore (M ∘ f) (Omit P b d) (Omit Q b d)) :
    DoubleSite (M ∘ f) A C P Q b d :=
  ⟨h.cut,h.cut',h.ne,h.tk.mapped M,t,h.cp,h.cq,h.both,h.both',h.p,h.q,h.meet,h.cover,o⟩

theorem DoubleSite.different (h : DoubleSite f A C P Q b d) (n : (f b).2 ≠ (f d).2) :
    CloseRanks f P Q :=
  h.junction.repair h.swap.junction n

theorem CloseRanks.unturn (h : CloseRanks (-f) Q P) : CloseRanks f P Q := by
  intro δ pos
  obtain ⟨M,a,s,o⟩ := h δ pos
  have r : PL.Made turn := (PL.linear (ContinuousLinearEquiv.neg ℝ (M := Strip))).made
  refine ⟨(turn.trans M).trans turn,(r.trans a).trans r,?_,reverse_order o⟩
  intro x
  change dist (-M (-x)) x < δ
  rw [← dist_neg_neg,neg_neg]
  exact s _

theorem CloseRanks.seq
    (h : ∀ ε > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M ε ∧
      CloseRanks (M ∘ f) P Q) : CloseRanks f P Q := by
  intro δ pos
  obtain ⟨M,a,s,w⟩ := h _ (half_pos pos)
  obtain ⟨N,c,t,g⟩ := w _ (half_pos pos)
  exact ⟨M.trans N,a.trans c,small_pair s t,g⟩

end
end Tame.Tip
end

/-! ## Intrexagon.CoincidentLevel -/
section

/-!
# A free level that isolates an exterior end or a middle end
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r z : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {u : Z}
variable {a d : ℝ}

structure Gate (f : ℝ → Strip) (A C : ℝ) (Q : Set ℝ) (b d z : ℝ) : Prop where
  same : (f b).2 = (f d).2
  low : (f b).1 < z
  high : z < (f d).1
  free : MissHeight f (Icc A C) (f b).2 z
  first : ∀ i ∈ Q, (f i).2 = (f b).2 → (f i).1 ≤ z → i = b

def Reach (f : ℝ → Strip) (A C : ℝ) (Q : Set ℝ) (b d : ℝ) :=
  ∃ z, Gate f A C Q b d z

theorem DoubleSite.gate (h : DoubleSite f A C P Q b d) (e : (f b).2 = (f d).2)
    (lo : (f b).1 < z) (hi : z ≤ (f d).1)
    (safe : ∀ i ∈ Omit Q b d, (f i).2 = (f b).2 → z ≤ (f i).1) : Reach f A C Q b d := by
  obtain ⟨x,c,ax,a⟩ := ((h.thin (f b).2).gaps h.tk.comp h.tk.cont h.tk.inj).exists_between lo
  refine ⟨x,e,ax,a.trans_le hi,c,?_⟩
  intro i m u q
  by_contra n
  have k : i ≠ d := fun y => (a.trans_le hi).not_ge (y ▸ q)
  exact a.not_ge ((safe _ ⟨m,n,k⟩ u).trans q)

theorem DoubleSite.or_gate (h : DoubleSite f A C P Q b d)
    (e : (f b).2 = (f d).2) (l : (f b).1 < (f d).1) :
    Reach f A C Q b d ∨ Reach (-f) A C P d b := by
  by_cases g : ∀ i ∈ Omit Q b d, (f i).2 = (f b).2 → (f d).1 ≤ (f i).1
  · exact Or.inl (h.gate e l le_rfl g)
  push Not at g
  obtain ⟨j,m,v,t⟩ := g
  right
  apply h.invert.swap.gate (z := -max (f b).1 (f j).1) (congrArg Neg.neg e.symm)
    (neg_lt_neg (max_lt l t)) (neg_le_neg (le_max_left _ _))
  intro i mi eq
  rw [omit_swap] at mi
  exact neg_le_neg ((h.ord i mi j m ((neg_injective eq).trans (e.symm.trans v.symm))).trans
    (le_max_right _ _))

theorem DoubleSite.distinct_heights (h : DoubleSite f A C P Q b d) (e : (f b).2 = (f d).2) :
    (f b).1 ≠ (f d).1 := fun v => h.ne
      (h.tk.inj (Ioo_subset_Icc_self h.cut) (Ioo_subset_Icc_self h.cut') (Prod.ext v e))

def LiftGate : Prop :=
  ∀ {f A C P Q b d z}, DoubleSite f A C P Q b d → Gate f A C Q b d z →
    CloseRanks f P Q

theorem DoubleSite.co_level (h : DoubleSite f A C P Q b d) (a : LiftGate)
    (e : (f b).2 = (f d).2) (l : (f b).1 < (f d).1) : CloseRanks f P Q := by
  rcases h.or_gate e l with ⟨_,g⟩|⟨_,g⟩
  · exact a h g
  exact (a h.invert.swap g).unturn

theorem DoubleSite.by_gate (h : DoubleSite f A C P Q b d) (a : LiftGate) :
    CloseRanks f P Q := by
  by_cases e : (f b).2 = (f d).2
  · rcases (h.distinct_heights e).lt_or_gt with p|p
    · exact h.co_level a e p
    exact h.swap.co_level a e.symm p
  exact h.different e

end
end Tame.Tip
end

/-! ## Intrexagon.GateShadow -/
section

/-!
# The two projected sets on opposite sides of the free level
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {u : Z}
variable {a d ρ : ℝ}
variable {X E : Set Z}

structure AboveGate (f : ℝ → Strip) (P : Set ℝ) (b z : ℝ) (E : Set Z) : Prop where
  comp : IsCompact E
  conn : IsPreconnected E
  hit : (f b).2 ∈ E
  other : ∃ v ∈ E, v ≠ (f b).2
  fromP : ∀ v ∈ E, ∃ i ∈ P, z ≤ (f i).1 ∧ (f i).2 = v
  near : ∃ ρ > 0, ∀ i ∈ P, z ≤ (f i).1 → dist (f i).2 (f b).2 < ρ → (f i).2 ∈ E

structure BelowGate (f : ℝ → Strip) (Q : Set ℝ) (b z : ℝ) (X : Set Z) : Prop where
  tip : SoleTip X (f b).2
  hit : (f b).2 ∈ X
  fromQ : ∀ v ∈ X, ∃ i ∈ Q, (f i).1 < z ∧ (f i).2 = v
  near : ∃ ρ > 0, ∀ i ∈ Q, (f i).1 ≤ z → dist (f i).2 (f b).2 < ρ → (f i).2 ∈ X

theorem Gate.above (g : Gate f A C Q b d z) (h : DoubleSite f A C P Q b d) :
    ∃ E, AboveGate f P b z E := by
  let D := {i ∈ P | z ≤ (f i).1}
  let B := shadow f D
  let E := closure (connectedComponentIn B (f b).2)
  have pd : D ⊆ P := fun _ m => m.1
  have sub := pd.trans h.tk.first
  have c := h.tk.cont.snd.mono sub
  have k : IsCompact D := h.cp.of_isClosed_subset
    ((h.tk.cont.fst.mono h.tk.first).preimage_isClosed_of_isClosed h.cp.isClosed isClosed_Ici) pd
  have kc : IsCompact B := k.image_of_continuousOn c
  have inc : E ⊆ B := closure_minimal (connectedComponentIn_subset _ _) kc.isClosed
  have md : d ∈ D := ⟨h.both'.1,g.high.le⟩
  have hit : (f b).2 ∈ B := ⟨d,md,g.same.symm⟩
  have inside (i) (mi : i ∈ D) (e : (f i).2 = (f b).2) :
      ∃ x y, x < y ∧ Icc x y ⊆ D ∧ Icc x y ∈ 𝓝[D] i ∧ shadow f (Icc x y) ⊆ E := by
    have lt := mi.2.lt_of_ne (g.free i (sub mi) e).symm
    have cont := h.tk.cont.fst.mono h.tk.first
    obtain ⟨x,y,l,w,n,_,t⟩ := (h.p.windows (f := f)).window mi.1 e
      ((cont i mi.1).eventually (lt_mem_nhds lt))
    have s : Icc x y ⊆ D := fun j m => ⟨w m,(t j m).le⟩
    have p := nhdsWithin_mono i pd n
    refine ⟨x,y,l,s,p,Subset.trans ?_ subset_closure⟩
    exact (isPreconnected_Icc.image _ (c.mono s)).subset_connectedComponentIn
      ⟨i,mem_of_mem_nhdsWithin mi p,e⟩ (image_mono s)
  refine ⟨E,kc.of_isClosed_subset isClosed_closure inc,
    isPreconnected_connectedComponentIn.closure,subset_closure (mem_connectedComponentIn hit),
    ?_,?_,?_⟩
  · obtain ⟨x,y,l,s,_,a⟩ := inside d md g.same.symm
    obtain ⟨j,mj,n⟩ := separates (h.thin (f b).2) l (s.trans sub)
    exact ⟨_,a ⟨_,mj,rfl⟩,n⟩
  · intro v m
    obtain ⟨i,w,e⟩ := inc m
    exact ⟨_,w.1,w.2,e⟩
  have lt (i) (mi : i ∈ D) (e : (f i).2 = (f b).2) :
      ∀ᶠ j in 𝓝[D] i, (f j).2 ∈ E := by
    obtain ⟨x,y,_,_,p,v⟩ := inside _ mi e
    exact (eventually_mem_set.mpr p).mono fun j m => v ⟨j,m,rfl⟩
  obtain ⟨r,p,y⟩ := localize k c lt
  exact ⟨_,p,fun _ m t => y _ ⟨m,t⟩⟩

theorem Gate.below (g : Gate f A C Q b d z) (h : DoubleSite f A C P Q b d) :
    ∃ X, BelowGate f Q b z X := by
  have c := h.tk.cont.mono h.tk.last
  obtain ⟨x,y,l,s,n,v,w⟩ := (h.q.windows (f := f)).window h.both.2 rfl
    ((c.fst b h.both.2).eventually (gt_mem_nhds g.low))
  let X := shadow f (Icc x y)
  refine ⟨X,⟨fun i => (f i).2,x,b,y,l,v rfl,c.snd.mono s,rfl,rfl,
    fun i m e => g.first i (s m) e (w _ m).le⟩,
    ⟨b,mem_of_mem_nhdsWithin h.both.2 n,rfl⟩,?_,?_⟩
  · rintro _ ⟨j,m,rfl⟩
    exact ⟨j,s m,w j m,rfl⟩
  have lt (i) (mi : i ∈ Q) (e : (f i).2 = (f b).2) :
      ∀ᶠ j in 𝓝[Q] i, (f j).1 ≤ z → (f j).2 ∈ X := by
    rcases le_or_gt (f i).1 z with t|t
    · obtain rfl := g.first i mi e t
      exact (eventually_mem_set.mpr n).mono fun j m _ => ⟨j,m,rfl⟩
    exact ((c.fst i mi).eventually (lt_mem_nhds t)).mono fun _ a q => (a.not_ge q).elim
  obtain ⟨r,p,k⟩ := localize h.cq c.snd lt
  exact ⟨r,p,fun i m t e => k i m e t⟩

theorem Gate.only (g : Gate f A C Q b d z) (h : DoubleSite f A C P Q b d)
    (a : AboveGate f P b z E) (v : BelowGate f Q b z X) : E ∩ X ⊆ {(f b).2} := by
  rintro x ⟨m,n⟩
  obtain ⟨i,mi,l,u⟩ := a.fromP x m
  obtain ⟨j,mj,r,t⟩ := v.fromQ x n
  by_contra q
  have omitted (k) (e : (f k).2 = x) : k ≠ b ∧ k ≠ d :=
    ⟨fun w => q (by rw [← e,w]; rfl),fun w => q (by rw [← e,w]; exact g.same.symm)⟩
  exact r.not_ge (l.trans (h.ord i ⟨mi,omitted _ u⟩ j ⟨mj,omitted _ t⟩ (u.trans t.symm)))

end
end Tame.Tip
end

/-! ## Intrexagon.BlankBoundary -/
section

/-!
# A compact neighborhood with boundary avoiding every projected contact
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {X O : Set Z} {u : Z}

theorem blank (th : Graph.Thin X) (o : O ∈ 𝓝 u) :
    ∃ B : Set Z, IsCompact B ∧ IsConnected B ∧ B ∈ 𝓝 u ∧ B ⊆ O ∧ Disjoint (frontier B) X := by
  obtain ⟨d,p,m⟩ := Metric.mem_nhds_iff.mp o
  obtain ⟨U,V,a,b,c,g,h,k⟩ := th.separate (isClosed_singleton (x := u))
    (isOpen_ball (x := u) (ε := d)).isClosed_compl
    (disjoint_singleton_left.mpr (fun x => x (mem_ball_self p)))
  have mu : u ∈ U := g rfl
  let T := pathComponentIn U u
  have op : IsOpen T := a.pathComponentIn _
  have sub : T ⊆ U := pathComponentIn_subset
  have dis : Disjoint (closure T) V := (c.mono_left sub).closure_left b
  have w : closure T ⊆ ball u d :=
    fun _ z => not_not.mp fun e => disjoint_left.mp dis z (h e)
  have cp := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,isBounded_ball.subset w⟩
  refine ⟨closure T,cp,(isPathConnected_pathComponentIn mu).isConnected.closure,
    mem_of_superset (op.mem_nhds (mem_pathComponentIn_self mu)) subset_closure,w.trans m,?_⟩
  apply disjoint_left.mpr
  intro v x y
  have vf : v ∈ frontier T := frontier_closure_subset x
  exact (k y).elim (fun z => frontier_reached a u vf z) (fun z => disjoint_left.mp dis vf.1 z)

end
end Tame.Engulf
end

/-! ## Intrexagon.AccessPatch -/
section

/-!
# One-sided access to a compact set of contacts
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

structure Patch (E X B D : Set Z) (M : Z ≃ₜ Z) : Prop where
  approx : PL.Made M
  off : ∀ x ∉ D, Germ M x
  remain : ∀ x ∈ E, M x ∈ X → x ∉ B ∧ Germ M x

variable {E X B D S K : Set Z} {u p : Z} {ρ : ℝ} {F H : Z ≃ₜ Z}

theorem patch_of_gate (k : IsCompact B) (c : IsConnected B) (sub : B ⊆ D)
    (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (op : IsOpen D)
    (cx : IsClosed X) (ce : IsClosed E) (pos : 0 < ρ) (good : closedBall p ρ ⊆ D ∩ Eᶜ)
    (e : PL.Made F) (g : ∀ x ∈ E ∪ Dᶜ, Germ F x)
    (f : MapsTo F (X ∩ frontier B) (ball p ρ)) (touch : (F '' B ∩ closedBall p ρ).Nonempty) :
    ∃ M, Patch E X B D M := by
  have within : F '' B ⊆ D := by
    rintro _ ⟨x,a,rfl⟩
    by_contra n
    have y : F x = x := F.injective (g _ (Or.inr n)).here
    rw [y] at n
    exact n (sub a)
  have gates : (F '' X) ∩ frontier (F '' B) ⊆ ball p ρ := by
    rw [← F.image_frontier]
    rintro _ ⟨⟨x,mx,rfl⟩,⟨y,my,a⟩⟩
    obtain rfl := F.injective a
    exact f ⟨mx,my⟩
  obtain ⟨H,a,w,t⟩ := evacuate_germs bd out op (k.image F.continuous)
    (c.image F F.continuous.continuousOn) within pos touch ce.isOpen_compl good
    (F.isClosedMap _ cx) gates
  refine ⟨(F.trans H).symm,(e.trans a).symm,
    fun x n => ((g x (Or.inr n)).join (w x n)).inverse,?_⟩
  intro v mv x
  have h := t _ (mem_image_of_mem F x)
  have eq : H (F ((F.trans H).symm v)) = v := (F.trans H).apply_symm_apply v
  obtain ⟨n,id0⟩ := h.resolve_left (fun bad => bad (eq.symm ▸ mv))
  have y := id0.here.symm.trans eq
  rw [y] at id0 n
  have z := g _ (Or.inl mv)
  exact ⟨fun q => n ⟨v,q,z.here⟩,(z.join id0).inverse⟩

theorem component_limit (cl : IsClosed K) (h : S ⊆ pathComponentIn Kᶜ p)
    (m : u ∈ closure S) (n : u ∉ K) : u ∈ pathComponentIn Kᶜ p := by
  by_contra b
  have f : u ∈ frontier (pathComponentIn Kᶜ p) :=
    ⟨closure_mono h m,fun a => b (interior_subset a)⟩
  exact frontier_reached cl.isOpen_compl p f n

theorem chosen_patch (cx : IsClosed X) (ce : IsClosed E) (conn : IsConnected (E ∪ Dᶜ))
    (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (op : IsOpen D)
    (c : IsPathConnected S) (sub : S ⊆ D \ E) (e : u ∈ closure S)
    (k : IsCompact B) (b : IsConnected B) (nb : B ∈ 𝓝 u)
    (inc : B ⊆ D ∩ {y | y ∈ X → y ∈ closure S}) (no : Disjoint (frontier B) (E ∩ X)) :
    ∃ M, Patch E X B D M := by
  obtain ⟨p,mp,sp⟩ := mem_closure_iff.mp e (interior B) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr nb)
  let K := E ∪ Dᶜ
  have ck : IsClosed K := ce.union op.isClosed_compl
  have i : Kᶜ ⊆ D := fun _ x => not_not.mp fun z => x (Or.inr z)
  have a0 : S ⊆ Kᶜ := fun _ m => not_or.mpr ⟨(sub m).2,fun a => a (sub m).1⟩
  have pn : p ∉ K := a0 sp
  have pc := c.subset_pathComponentIn sp a0
  have gate : X ∩ frontier B ⊆ pathComponentIn Kᶜ p := by
    rintro x ⟨m,w⟩
    have a := inc (k.isClosed.frontier_subset w)
    exact component_limit ck pc (a.2 m) (not_or.mpr
      ⟨fun q => disjoint_left.mp no w ⟨q,m⟩,fun q => q a.1⟩)
  obtain ⟨ρ,pos,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ck.isOpen_compl.mem_nhds pn)
  have bound := bd.subset (pathComponentIn_subset.trans i : pathComponentIn Kᶜ p ⊆ D)
  have cp : IsCompact (insert p (X ∩ frontier B)) :=
    ((k.of_isClosed_subset isClosed_frontier k.isClosed.frontier_subset).inter_left cx).insert p
  obtain ⟨F,w,g,z⟩ := compress_germs ck conn pn bound cp
    (insert_subset (mem_pathComponentIn_self pn) gate) (mem_pathComponentIn_self pn)
    isOpen_ball (mem_ball_self pos)
  refine patch_of_gate k b (fun _ m => (inc m).1) bd out op cx ce pos
    (fun _ y => ⟨i (l y),fun t => l y (Or.inl t)⟩) w
    (fun _ m => g _ (fun t => pathComponentIn_subset t m))
    (fun _ x => z (Or.inr x)) ?_
  exact ⟨F p,⟨p,interior_subset mp,rfl⟩,ball_subset_closedBall (z (mem_insert _ _))⟩

theorem Patch.unchanged (h : Patch E X B D F) {v : Z} (a : v ∈ E) (x : F v ∈ X) :
    F v = v ∧ v ∉ B ∧ v ∈ X := by
  obtain ⟨n,k⟩ := h.remain v a x
  exact ⟨k.here,n,by rwa [k.here] at x⟩

end
end Tame.Engulf
end

/-! ## Intrexagon.BarrierMotion -/
section

/-!
# Clearing a closed window while protecting selected contact germs
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

/-- A barrier accessible inside a working disk. The window B may be chosen
before the compact trace E is known. -/
structure Window (U X T B D : Set Z) (u : Z) : Prop where
  cx : IsClosed X
  side : U ⊆ X
  bd : Bornology.IsBounded D
  out : IsConnected Dᶜ
  op : IsOpen D
  compact : IsCompact B
  conn : IsConnected B
  nb : B ∈ 𝓝 u
  clean : Disjoint (frontier B) T
  gate : ∃ S, IsPathConnected S ∧ S ⊆ D ∩ U ∧ u ∈ closure S ∧
    B ⊆ D ∩ {y | y ∈ X → y ∈ closure S}

variable {U X T B D S : Set Z} {u : Z}

/-- Small scale path access is only required for approaching the center
and the germ of the closed side, never on the entire boundary. -/
def Port (U X : Set Z) (u : Z) :=
  ∀ D ∈ 𝓝 u, ∃ S : Set Z, IsPathConnected S ∧ S ⊆ D ∩ U ∧
    u ∈ closure S ∧ ∀ᶠ y in 𝓝 u, y ∈ X → y ∈ closure S

theorem Port.window (h : Port U X u) (cx : IsClosed X) (sub : U ⊆ X)
    (t : Graph.Thin T) (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (op : IsOpen D)
    (m : u ∈ D) : ∃ B, Window U X T B D u := by
  obtain ⟨S,k,z,p,q⟩ := h D (op.mem_nhds m)
  obtain ⟨B,cb,b,n,i,x⟩ := blank (O := D ∩ {y | y ∈ X → y ∈ closure S})
    t (inter_mem (op.mem_nhds m) q)
  exact ⟨B,cx,sub,bd,out,op,cb,b,n,x,S,k,z,p,i⟩

theorem Port.disk (h : Port U X u) (cx : IsClosed X) (sub : U ⊆ X)
    (t : Graph.Thin T) {ρ : ℝ} (pos : 0 < ρ) :
    ∃ B, Window U X T B (ball u ρ) u :=
  h.window cx sub t isBounded_ball (square_exterior u pos) isOpen_ball (mem_ball_self pos)

end
end Tame.Engulf
end

/-! ## Intrexagon.TightGraph -/
section

/-!
# Tight separation at a finite slope in a fixed frame
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

def Cone (A B : Set Z) (m : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, i.2 - j.2 ≤ m * |i.1 - j.1|

def Slope (g : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ x y, g x - g y ≤ M * |x-y|

structure Tight (A B : Set Z) (M : ℝ) (g : ℝ → ℝ) : Prop where
  pos : 0 ≤ M
  bound : Slope g M
  lower : ∀ i ∈ A, i.2 ≤ g i.1
  upper : ∀ j ∈ B, g j.1 ≤ j.2
  equal : ∀ x, g x.1 = x.2 → (x ∈ A ↔ x ∈ B)

variable {A B : Set Z} {m M : ℝ} {g : ℝ → ℝ} {i j : Z} {x y : ℝ}

theorem Slope.cont (h : Slope g M) (p : 0 ≤ M) : Continuous g := by
  suffices LipschitzWith ⟨M,p⟩ g from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,abs_sub_le_iff]
  exact ⟨h _ _,by rw [abs_sub_comm x y]; exact h y x⟩

def base (M x : ℝ) (z : Z) : ℝ := z.2 - M * |x-z.1|
def roof (M x : ℝ) (z : Z) : ℝ := z.2 + M * |x-z.1|

theorem Cone.gap (h : Cone A B m) (p : 0 ≤ m) (l : m < M) (a : i ∈ A) (b : j ∈ B)
    (x : ℝ) : base M x i ≤ roof M x j ∧ (base M x i = roof M x j → i = j ∧ i.1 = x) := by
  have k : i.2 - j.2 ≤ m * (|x-i.1| + |x-j.1|) :=
    (h i a j b).trans (mul_le_mul_of_nonneg_left (by
      rw [abs_sub_comm x i.1]; exact abs_sub_le _ _ _) p)
  have z : 0 ≤ |x-i.1| + |x-j.1| := by positivity
  unfold base roof
  constructor
  · linarith only [k,mul_le_mul_of_nonneg_right l.le z]
  intro e
  have s : |x-i.1| + |x-j.1| = 0 :=
    le_antisymm (le_of_not_gt fun a => by
      linarith only [e,k,mul_lt_mul_of_pos_right l a]) z
  obtain ⟨u,v⟩ := add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _) |>.mp s
  have ei := sub_eq_zero.mp (abs_eq_zero.mp u)
  have ej := sub_eq_zero.mp (abs_eq_zero.mp v)
  rw [u,v,mul_zero,sub_zero,add_zero] at e
  exact ⟨Prod.ext (ei.symm.trans ej) e,ei.symm⟩

theorem base_bound (p : 0 ≤ M) (i : Z) (x y : ℝ) :
    base M x i - base M y i ≤ M * |x-y| := by
  have l := abs_sub_le y x i.1
  rw [abs_sub_comm y x] at l
  unfold base
  linarith only [mul_le_mul_of_nonneg_left l p]

theorem roof_bound (p : 0 ≤ M) (j : Z) (x y : ℝ) :
    roof M x j - roof M y j ≤ M * |x-y| := by
  unfold roof
  linarith only [mul_le_mul_of_nonneg_left (abs_sub_le x y j.1) p]

theorem Cone.tight (h : Cone A B m) (p : 0 ≤ m) (l : m < M)
    (ca : IsCompact A) (cb : IsCompact B) (na : A.Nonempty) (nb : B.Nonempty) :
    ∃ g, Tight A B M g := by
  have pm := p.trans l.le
  choose P a u using fun x => ca.exists_isMaxOn na (f := base M x)
    (by unfold base; fun_prop)
  choose Q b v using fun x => cb.exists_isMinOn nb (f := roof M x)
    (by unfold roof; fun_prop)
  let f (x) := base M x (P x)
  let r (x) := roof M x (Q x)
  let g (x) := (f x + r x) / 2
  have fj (x y) : f x - f y ≤ M * |x-y| :=
    (sub_le_sub_left (show base M y (P x) ≤ f y from u y (a x)) (f x)).trans
      (base_bound pm _ _ _)
  have rj (x y) : r x - r y ≤ M * |x-y| :=
    (sub_le_sub (show r x ≤ roof M x (Q y) from v x (b y)) le_rfl : r x - r y ≤ roof M x (Q y) - r y).trans
      (roof_bound pm _ _ _)
  have fg (x) : f x ≤ g x ∧ g x ≤ r x := by
    have t : f x ≤ r x := (h.gap p l (a x) (b x) x).1
    dsimp only [g]
    constructor <;> linarith only [t]
  have bot (i) (m : i ∈ A) : i.2 ≤ f i.1 := by
    have w : base M i.1 i ≤ f i.1 := u _ m
    simpa only [base,sub_self,abs_zero,mul_zero,sub_zero] using w
  have top (j) (m : j ∈ B) : r j.1 ≤ j.2 := by
    have w : r j.1 ≤ roof M j.1 j := v _ m
    simpa only [roof,sub_self,abs_zero,mul_zero,add_zero] using w
  refine ⟨g,pm,?_,fun i m => (bot i m).trans (fg _).1,
    fun j m => (fg _).2.trans (top j m),?_⟩
  · intro x y
    dsimp only [g]
    linarith only [fj x y,rj x y]
  intro z e
  dsimp only [g] at e
  constructor
  · intro m
    have t : base M z.1 z = roof M z.1 (Q z.1) := by
      change base M z.1 z = r z.1
      simp only [base,sub_self,abs_zero,mul_zero,sub_zero]
      linarith only [e,bot _ m,show f z.1 ≤ r z.1 from (fg _).1.trans (fg _).2]
    rw [((h.gap p l m (b _) _).2 t).1]
    exact b _
  intro m
  have t : base M z.1 (P z.1) = roof M z.1 z := by
    change f z.1 = roof M z.1 z
    simp only [roof,sub_self,abs_zero,mul_zero,add_zero]
    linarith only [e,top _ m,show f z.1 ≤ r z.1 from (fg _).1.trans (fg _).2]
  rw [← ((h.gap p l (a _) m _).2 t).1]
  exact a _

end
end Tame.Engulf
end

/-! ## Intrexagon.OpenSides -/
section

/-!
# Local access to finite unions of overlapping open sides
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

/-- The germ of one open side near a contact is locally joinable. -/
structure Side (U : Set Z) (u : Z) : Prop where
  op : IsOpen U
  touch : u ∈ closure U
  close : ∀ D ∈ 𝓝 u, ∃ S, IsPathConnected S ∧ S ⊆ D ∩ U ∧
    ∀ᶠ x in 𝓝 u, x ∈ U → x ∈ S

def Overlap (U V : Set Z) (u : Z) := u ∈ closure (U ∩ V)

variable {U V S D : Set Z} {u : Z} {J : Z ≃ₜ Z}

theorem Side.pull (h : Side U (J u)) : Side (J ⁻¹' U) u := by
  refine ⟨h.op.preimage J.continuous,by rw [← J.preimage_closure]; exact h.touch,?_⟩
  intro D n
  have o : J.symm ⁻¹' D ∈ 𝓝 (J u) :=
    J.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using n)
  obtain ⟨S,c,a,e⟩ := h.close _ o
  refine ⟨J.symm '' S,c.image J.symm.continuous,?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩
    exact ⟨(a m).1,by simpa only [mem_preimage,J.apply_symm_apply] using (a m).2⟩
  filter_upwards [J.continuous.continuousAt.eventually e] with x t using fun z =>
    ⟨J x,t z,J.symm_apply_apply x⟩

def above : Set Z := {x | 0 < x.2}
def below : Set Z := {x | x.2 < 0}

theorem closure_above : closure above = belowᶜ := by
  change closure (Prod.snd ⁻¹' Ioi (0:ℝ) : Set Z) = _
  rw [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd,closure_Ioi]
  ext; simp [below]

theorem closure_below : closure below = aboveᶜ := by
  change closure (Prod.snd ⁻¹' Iio (0:ℝ) : Set Z) = _
  rw [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd,closure_Iio]
  ext; simp [above]

theorem side_convex (c : Convex ℝ U) (o : IsOpen U) (m : u ∈ closure U) : Side U u := by
  refine ⟨o,m,?_⟩
  intro D n
  obtain ⟨r,p,a⟩ := Metric.mem_nhds_iff.mp n
  exact ⟨ball u r ∩ U,((convex_ball u r).inter c).isPathConnected
    (mem_closure_iff.mp m _ isOpen_ball (mem_ball_self p)),inter_subset_inter a Subset.rfl,
    by filter_upwards [ball_mem_nhds u p] with _ x using fun y => ⟨x,y⟩⟩

theorem up_side (z : u.2 = 0) : Side above u :=
  side_convex (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    (isOpen_lt continuous_const continuous_snd)
    (by rw [closure_above]; simp [below,z])

theorem down_side (z : u.2 = 0) : Side below u :=
  side_convex (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    (isOpen_lt continuous_snd continuous_const)
    (by rw [closure_below]; simp [above,z])

theorem Side.port (a : Side U u) : Port U (closure U) u := by
  intro D n
  obtain ⟨S,c,q,e⟩ := a.close _ n
  obtain ⟨O,r,o,i⟩ := _root_.mem_nhds_iff.mp (show {x | x ∈ U → x ∈ S} ∈ 𝓝 u from e)
  have sub : O ∩ U ⊆ S := fun _ x => r x.1 x.2
  have t {x} (mx : x ∈ O) (z : x ∈ closure U) : x ∈ closure S :=
    closure_mono sub (o.inter_closure ⟨mx,z⟩)
  exact ⟨S,c,q,t i a.touch,by filter_upwards [o.mem_nhds i] with x m using t m⟩

theorem Side.star {s : Set (Set Z)} (fin : s.Finite) (sides : ∀ V ∈ s, Side V u)
    (root : U ∈ s) (links : ∀ V ∈ s, Overlap U V u) : Side (⋃₀ s) u := by
  have a := sides _ root
  refine ⟨isOpen_sUnion (fun V v => (sides V v).op),
    closure_mono (subset_sUnion_of_mem root) a.touch,?_⟩
  intro D n
  obtain ⟨S,c,b,e⟩ := a.close _ n
  obtain ⟨p,m⟩ := c.nonempty
  have sub : S ⊆ D ∩ ⋃₀ s := b.trans (inter_subset_inter Subset.rfl (subset_sUnion_of_mem root))
  let C := pathComponentIn (D ∩ ⋃₀ s) p
  refine ⟨C,isPathConnected_pathComponentIn (sub m),pathComponentIn_subset,?_⟩
  have all : ∀ᶠ x in 𝓝 u, ∀ V ∈ s, x ∈ V → x ∈ C := by
    apply (eventually_all_finite fin).mpr
    intro V v
    obtain ⟨T,d,f,g⟩ := (sides V v).close _ n
    obtain ⟨z,⟨l,h⟩,w,k⟩ := mem_closure_iff_nhds.mp (links _ v)
      {x | (x ∈ U → x ∈ S) ∧ (x ∈ V → x ∈ T)} (e.and g)
    have q : T ⊆ D ∩ ⋃₀ s := f.trans (inter_subset_inter Subset.rfl (subset_sUnion_of_mem v))
    have both := c.union d ⟨z,l w,h k⟩
    have r : S ∪ T ⊆ C := both.subset_pathComponentIn (Or.inl m) (union_subset sub q)
    exact g.mono fun _ t x => r (Or.inr (t x))
  filter_upwards [all] with x h
  rintro ⟨V,v,z⟩
  exact h V v z

end
end Tame.Engulf
end

/-! ## Intrexagon.ChooseBand -/
section

/-!
# Selecting a terminal band by inclusion of open side germs
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

def opposite (V : Set Z) := (closure V)ᶜ

def sector (u : Z) (V : Set Z) : Filter.Germ (𝓝 u) Prop := ↑(fun x => x ∈ V)

variable {ι : Type*} {U V W E T : Set Z} {u : Z} {s t : Set (Set Z)} {S : ι → Set (Set Z)}

theorem sector_le : sector u U ≤ sector u V ↔ ∀ᶠ x in 𝓝 u, x ∈ U → x ∈ V := by
  unfold sector
  rw [Filter.Germ.coe_le]
  rfl

theorem opposite_of_separate (o : IsOpen U) (n : ¬ Overlap U V u) :
    sector u U ≤ sector u (opposite V) := by
  apply sector_le.mpr
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show u ∉ closure (U ∩ V) from n)]
    with x h using fun m a => h (o.inter_closure ⟨m,a⟩)

theorem sector_strict (o : IsOpen U) (n : ¬ Overlap U V u)
    (e : ∃ᶠ x in 𝓝 u, x ∉ U ∧ x ∈ opposite V) : sector u U < sector u (opposite V) := by
  refine lt_of_le_not_ge (opposite_of_separate o n) fun k => ?_
  obtain ⟨x,⟨m,r⟩,h⟩ := (e.and_eventually (sector_le.mp k)).exists
  exact m (h r)

/-- Each open side in the pool points into some movable band. Whenever
two incident sides fail to meet, we may turn to a larger side in the pool. -/
theorem choose_band (p : s.Finite) (n : s.Nonempty)
    (a : ∀ U ∈ s, ∃ i, U ∈ S i ∧ (S i).Finite ∧ (∀ V ∈ S i, Side V u) ∧
      ∀ V ∈ S i, ¬ Overlap U V u →
        opposite V ∈ s ∧ sector u U < sector u (opposite V)) :
    ∃ i, ∃ U ∈ s, U ∈ S i ∧ Side (⋃₀ S i) u := by
  obtain ⟨U,m,h⟩ := p.exists_maximalFor (sector u) _ n
  obtain ⟨i,q,f,b,t⟩ := a U m
  refine ⟨i,U,m,q,Side.star f b q ?_⟩
  intro V v
  by_contra y
  obtain ⟨r,z⟩ := t V v y
  exact z.not_ge (h r z.le)

theorem choose_free (p : s.Finite) (n : s.Nonempty)
    (a : ∀ U ∈ s, ∃ i, U ∈ S i)
    (b : ∀ i, (S i).Finite)
    (c : ∀ i, ∀ V ∈ S i, Side V u ∧ opposite V ∈ s)
    (d : ∀ i, (S i).Nonempty → ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ S i)) :
    ∃ i, ∃ U ∈ s, U ∈ S i ∧ Side (⋃₀ S i) u := by
  apply choose_band p n
  intro U m
  obtain ⟨i,h⟩ := a U m
  refine ⟨i,h,b i,fun V v => (c i V v).1,?_⟩
  intro V v l
  refine ⟨(c i V v).2,sector_strict (c i U h).1.op l ?_⟩
  exact (d i ⟨_,h⟩).mono fun _ e => ⟨fun q => e (subset_closure (subset_sUnion_of_mem h q)),
    fun q => e (closure_mono (subset_sUnion_of_mem v) q)⟩

theorem escapes (q : Graph.Thin T) (m : u ∈ E) (mu : u ∈ W)
    (o : IsOpen W) (c : IsConnected (E ∪ Wᶜ)) (other : (Wᶜ).Nonempty)
    (sub : (E ∩ closure U) ∩ W ⊆ T) : ∃ᶠ x in 𝓝 u, x ∈ opposite U := by
  by_contra n
  have e : ∀ᶠ x in 𝓝 u, x ∈ closure U := by simpa [opposite] using (not_frequently.mp n)
  obtain ⟨O,p,a,b⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds mu) e)
  have s : E ∪ Wᶜ ⊆ Oᶜ ∪ T := by
    intro x mx
    by_cases z : x ∈ O
    · exact Or.inr (sub ⟨⟨mx.resolve_right (fun w => w (p z).1),(p z).2⟩,(p z).1⟩)
    exact Or.inl z
  obtain ⟨v,d⟩ := other
  have i := q.isolated a.isClosed_compl c.isPreconnected s (Or.inl m) (fun x => x b)
  exact d ((i (Or.inl m) (Or.inr d)) ▸ mu)

end
end Tame.Engulf
end

/-! ## Intrexagon.BandWindow -/
section

/-!
# Uniform windows for finite band separation
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {ι : Type*} {U V T B D E : Set Z} {u : Z} {s : Set (Set Z)} {S : ι → Set (Set Z)}
  {G : Z ≃ₜ Z}

/-- Every later trace satisfying the same side conditions can use the
same window. The additional regular-side step is unnecessary here. -/
theorem Window.tight (w : Window U (closure U) T B D u)
    (ce : IsClosed E) (avoid : Disjoint E U) (c : IsConnected (E ∪ Dᶜ))
    (r : (E ∩ closure U) ∩ D ⊆ T) : ∃ G, Patch E (closure U) B D G := by
  obtain ⟨S,h,p,q,b⟩ := w.gate
  have s : S ⊆ D \ E := fun _ m =>
    ⟨(p m).1,disjoint_left.mp avoid.symm (p m).2⟩
  exact chosen_patch w.cx ce c w.bd w.out w.op h s q w.compact w.conn w.nb b
    (disjoint_left.mpr fun _ k m => disjoint_left.mp w.clean k
      (r ⟨m,(b (w.compact.isClosed.frontier_subset k)).1⟩))

theorem free_window (p : s.Finite) (n : s.Nonempty)
    (a : ∀ U ∈ s, ∃ i, U ∈ S i)
    (b : ∀ i, (S i).Finite)
    (c : ∀ i, ∀ V ∈ S i, Side V u ∧ opposite V ∈ s)
    (t0 : Graph.Thin T)
    (d : ∀ i, (S i).Nonempty → ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ S i)) :
    ∃ i, (S i).Nonempty ∧ ∀ ρ > 0, ∃ B,
      Window (⋃₀ S i) (closure (⋃₀ S i)) T B (ball u ρ) u := by
  obtain ⟨i,U,_,x,e⟩ := choose_free p n a b c d
  exact ⟨i,⟨_,x⟩,fun _ h => e.port.disk isClosed_closure subset_closure t0 h⟩

theorem Patch.fewer {X : Set Z} (m : Patch E X B D G) : G '' E ∩ X ⊆ (E ∩ X) \ B := by
  rintro _ ⟨⟨x,h,rfl⟩,q⟩
  obtain ⟨e,n,r⟩ := m.unchanged h q
  rw [e]
  exact ⟨⟨h,r⟩,n⟩

end
end Tame.Engulf
end

/-! ## Intrexagon.BandSystem -/
section

/-!
# Finite systems of band constraints
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

/-- Open sides forbidden at a band. A constraint between two larger
groups can assign the same side at many bands. -/
structure Layout {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (E : ι → Set Z)
    (W : ι → Set (Set Z)) : Prop where
  finite : ∀ i, (W i).Finite
  avoids : ∀ i, ∀ V ∈ W i, Disjoint (E i) V
  facing : ∀ i j, R i j → ∃ V ∈ W i, opposite V ∈ W j ∧ closure (opposite V) = Vᶜ
  tight : ∀ i, ∀ V ∈ W i, ∀ x ∈ D, x ∈ E i → x ∈ closure V →
    Side V x ∧ ∃ j, R i j ∧ x ∈ E j ∧ opposite V ∈ W j ∧ x ∈ closure (opposite V)

structure Field {ι : Type*} (D : Set Z) (E : ι → Set Z) : Prop where
  op : IsOpen D
  comp : ∀ i, IsCompact (E i)
  attached : ∃ L, D ⊆ L ∧ Bornology.IsBounded L ∧ ∀ i, IsConnected (E i ∪ Lᶜ)

def active {ι : Type*} (R : ι → ι → Prop) (E : ι → Set Z) (x : Z) :=
  {i | x ∈ E i ∧ ∃ j, R i j ∧ x ∈ E j}

def sparse {ι : Type*} (D T : Set Z) (R : ι → ι → Prop) (E : ι → Set Z) :=
  ∀ x ∈ D, (active R E x).Nonempty → x ∈ T

def contacts {ι : Type*} (E : ι → Set Z) (W : ι → Set (Set Z)) (u : Z) (i : ι) :=
  {V ∈ W i | u ∈ E i ∧ u ∈ closure V}

variable {ι : Type*} {R : ι → ι → Prop} {D T V B : Set Z} {u : Z} {E : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι}

theorem Layout.fin (a : Layout D R E W) (u : Z) (i : ι) : (contacts E W u i).Finite :=
  (a.finite _).subset (fun _ m => m.1)

theorem Layout.present (a : Layout D R E W) (m : u ∈ D) :
    i ∈ active R E u ↔ (contacts E W u i).Nonempty := by
  constructor
  · rintro ⟨h,j,r,z⟩
    obtain ⟨V,v,o,_⟩ := a.facing _ _ r
    exact ⟨V,v,h,not_not.mp (disjoint_left.mp (a.avoids j _ o) z)⟩
  rintro ⟨V,v,h,z⟩
  obtain ⟨j,r,x,_⟩ := (a.tight i _ v _ m h z).2
  exact ⟨h,j,r,x⟩

theorem Layout.sides (a : Layout D R E W) (m : u ∈ D) (h : V ∈ contacts E W u i) :
    Side V u ∧ opposite V ∈ ⋃ j, contacts E W u j := by
  obtain ⟨s,j,_,z,q,b⟩ := a.tight i _ h.1 _ m h.2.1 h.2.2
  exact ⟨s,mem_iUnion.mpr ⟨j,q,z,b⟩⟩

theorem Layout.cover (a : Layout D R E W) (t : sparse D T R E) (i : ι) :
    (E i ∩ closure (⋃₀ W i)) ∩ D ⊆ T := by
  rw [(a.finite i).closure_sUnion]
  rintro x ⟨⟨h,k⟩,m⟩
  obtain ⟨V,p,b⟩ := mem_iUnion₂.mp k
  exact t x m ⟨i,(a.present m).mpr ⟨V,p,h,b⟩⟩

theorem Field.upper [Finite ι] (a : Field D E) (u : Z) (R : ι → ι → Prop) :
    ∀ᶠ x in 𝓝 u, active R E x ⊆ active R E u := by
  have h : ∀ᶠ x in 𝓝 u, ∀ i, x ∈ E i → u ∈ E i := by
    apply eventually_all.mpr
    intro i
    by_cases m : u ∈ E i
    · exact Eventually.of_forall fun _ _ => m
    filter_upwards [(a.comp i).isClosed.isOpen_compl.mem_nhds m] with x n using
      fun z => (n z).elim
  filter_upwards [h] with x e
  rintro i ⟨v,j,r,w⟩
  exact ⟨e _ v,j,r,e _ w⟩

theorem Field.small (a : Field D E) (i : ι) {ρ : ℝ} (p : 0 < ρ) (s : ball u ρ ⊆ D) :
    IsConnected (E i ∪ (ball u ρ)ᶜ) := by
  obtain ⟨L,h,b,x⟩ := a.attached
  obtain ⟨r,z,y⟩ := b.subset_ball_lt 0 (0 : Z)
  have d : (Lᶜ).Nonempty := (square_exterior _ z).nonempty.mono (compl_subset_compl.mpr y)
  have l : Lᶜ ⊆ (ball u ρ)ᶜ := compl_subset_compl.mpr (s.trans h)
  have t := IsConnected.union (d.mono (subset_inter (subset_union_right (s := E i)) l))
    (x i) (square_exterior u p)
  rwa [union_assoc,union_eq_self_of_subset_left l] at t

theorem Field.restrict (a : Field D E) (s : B ⊆ D) (o : IsOpen B) : Field B E := by
  obtain ⟨L,h,b,x⟩ := a.attached
  exact ⟨o,a.comp,L,s.trans h,b,x⟩

theorem Layout.eligible [Finite ι] (a : Layout D R E W) (f : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E) (m : u ∈ D)
    (n : (active R E u).Nonempty) :
    ∃ i ∈ active R E u, ∀ ρ > 0, ∃ B, Window (⋃₀ contacts E W u i)
      (closure (⋃₀ contacts E W u i)) T B (ball u ρ) u := by
  let s := ⋃ i, contacts E W u i
  have fin : s.Finite := finite_iUnion (a.fin u)
  have nz : s.Nonempty := by
    obtain ⟨i,h⟩ := n
    exact ((a.present m).mp h).mono (subset_iUnion _ i)
  have freq (i : ι) (h : (contacts E W u i).Nonempty) :
      ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ contacts E W u i) := by
    have x := (a.present m).mpr h
    obtain ⟨r,z,y⟩ := Metric.mem_nhds_iff.mp (f.op.mem_nhds m)
    apply escapes q x.1 (mem_ball_self z) isOpen_ball (f.small i z y)
      (square_exterior u z).nonempty
    exact Subset.trans (inter_subset_inter
      (inter_subset_inter Subset.rfl (closure_mono (sUnion_mono (fun _ z => z.1))))
      y) (a.cover t i)
  obtain ⟨i,h,z⟩ := free_window fin nz (fun _ k => mem_iUnion.mp k) (a.fin u)
    (fun _ _ v => a.sides m v) q freq
  exact ⟨i,(a.present m).mpr h,z⟩

theorem Layout.buffer (a : Layout D R E W) (h : u ∈ E i) :
    ∀ᶠ x in 𝓝 u, ∀ V ∈ W i, x ∈ closure V → V ∈ contacts E W u i := by
  apply (eventually_all_finite (a.finite i)).mpr
  intro V v
  by_cases y : u ∈ closure V
  · exact Eventually.of_forall fun _ _ => ⟨v,h,y⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds y] with x e using fun z => (e z).elim

end
end Tame.Clear
end

/-! ## Intrexagon.Liftable -/
section

/-!
# A height taper that preserves an arbitrary planar support
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

/-- A planar movement can be placed in any free band over the same set.
This property composes even when the set has several components. -/
def Liftable (D : Set Z) (G : Z ≃ₜ Z) :=
  ∀ s : ℝ → ℝ, Continuous s → (∀ z, s z ∈ Icc (0:ℝ) 1) →
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧
      (∀ x, (M x).1 = x.1) ∧ (∀ x, s x.1 = 0 → M x = x) ∧
      (∀ x, x.2 ∉ D → M x = x) ∧ (∀ x, s x.1 = 1 → (M x).2 = G x.2)

variable {D B : Set Z} {G H : Z ≃ₜ Z} {u : Z} {ρ : ℝ}

theorem Liftable.refl (D : Set Z) : Liftable D (Homeomorph.refl Z) :=
  fun _ _ _ => ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Liftable.mono (g : Liftable D G) (t : D ⊆ B) : Liftable B G := by
  intro s p q
  obtain ⟨M,m,h,e,x,f⟩ := g s p q
  exact ⟨M,m,h,e,fun _ z => x _ (fun o => z (t o)),f⟩

theorem Liftable.trans (g : Liftable D G) (h : Liftable D H) : Liftable D (G.trans H) := by
  intro s p q
  obtain ⟨M,m,k,e,x,f⟩ := g s p q
  obtain ⟨N,n,y,t,d,w⟩ := h s p q
  refine ⟨M.trans N,m.trans n,fun z => (y _).trans (k z),?_,?_,?_⟩
  · intro z a
    rw [Homeomorph.trans_apply,e _ a,t _ a]
  · intro z a
    rw [Homeomorph.trans_apply,x _ a,d _ a]
  intro z a
  rw [Homeomorph.trans_apply,w _ (by rwa [k]),f _ a,Homeomorph.trans_apply]

theorem lift_ball (ap : PL.Made G) (p : 0 < ρ) (w : Tip.Supported G u ρ) :
    Liftable (ball u ρ) G := by
  intro s d v
  obtain ⟨M,m,e⟩ := w.taper ap p d (fun t => (v t).1)
  refine ⟨M,m,?_,?_,?_,?_⟩
  · intro x
    rw [e,Tip.tube]
  · intro x n
    rw [e,Tip.tube,n]
    simp [Tip.pinch]
  · intro x n
    have z : ρ ≤ dist x.2 u := not_lt.mp n
    rw [e,Tip.tube,w.pinch_fixed (by rw [abs_of_nonneg (v _).1]; exact (v _).2) z]
  intro x y
  rw [e,Tip.tube,y,Tip.pinch_one]

end
end Tame.Clear
end

/-! ## Intrexagon.BandRespect -/
section

/-!
# Successive plane motions keeping the same barriers
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

/-- Fix a neighborhood of every point that ends on a protected side. -/
structure Move (D A B X : Set Z) (G : Z ≃ₜ Z) : Prop where
  approx : PL.Made G
  lift : Liftable D G
  off : ∀ x ∉ D, Engulf.Germ G x
  image : G '' A = B
  fix : ∀ x ∈ A, G x ∈ X → Engulf.Germ G x

def Respects {ι : Type*} (D : Set Z) (W : ι → Set (Set Z)) (E F : ι → Set Z) :=
  ∀ i, ∃ G, Move D (E i) (F i) (closure (⋃₀ W i)) G

variable {ι : Type*} {R : ι → ι → Prop} {D T V B : Set Z} {u : Z} {E F H : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι} {G M : Z ≃ₜ Z}
variable {A C X Y : Set Z}

theorem Move.refl (D A X : Set Z) : Move D A A X (Homeomorph.refl Z) :=
  ⟨(PL.linear (ContinuousLinearEquiv.refl ℝ Z)).made,Liftable.refl _,
    fun _ _ => Eventually.of_forall fun _ => rfl,Set.image_id _,
    fun _ _ _ => Eventually.of_forall fun _ => rfl⟩

theorem Move.trans (g : Move D A B X G) (h : Move D B C X M) :
    Move D A C X (G.trans M) := by
  refine ⟨g.approx.trans h.approx,g.lift.trans h.lift,fun x n => (g.off x n).join (h.off x n),?_,?_⟩
  · rw [← h.image,← g.image,image_image]
    rfl
  intro x z v
  have l : G x ∈ B := g.image ▸ mem_image_of_mem G z
  have q := h.fix _ l v
  have r := g.fix _ z (by rw [← q.here]; exact v)
  rw [r.here] at q
  exact r.join q

theorem Move.protect (g : Move D A B X G) (x : Z) (m : x ∈ B) (v : x ∈ X) :
    x ∈ A ∧ Engulf.Germ G x := by
  rw [← g.image] at m
  obtain ⟨y,h,rfl⟩ := m
  have t := g.fix _ h v
  rw [t.here]
  exact ⟨h,t⟩

theorem Move.restrict (g : Move D A B X G) (h : Y ⊆ X) : Move D A B Y G :=
  ⟨g.approx,g.lift,g.off,g.image,fun _ z m => g.fix _ z (h m)⟩

theorem Move.attached (g : Move D A B X G) (c : IsConnected (A ∪ Dᶜ)) :
    IsConnected (B ∪ Dᶜ) := by
  have eq : G '' Dᶜ = Dᶜ := by
    have e (x) (h : x ∈ Dᶜ) : G x = x := (g.off x h).here
    exact Subset.antisymm (by rintro _ ⟨x,h,rfl⟩; rwa [e _ h])
      (fun x h => ⟨x,h,e _ h⟩)
  have q := c.image G G.continuous.continuousOn
  rwa [image_union,eq,g.image] at q

theorem Respects.refl (D : Set Z) (W : ι → Set (Set Z)) (E : ι → Set Z) : Respects D W E E :=
  fun _ => ⟨_,Move.refl _ _ _⟩

theorem Respects.trans (f : Respects D W E F) (h : Respects D W F H) : Respects D W E H := by
  intro i
  obtain ⟨G,g⟩ := f i
  obtain ⟨M,m⟩ := h i
  exact ⟨_,g.trans m⟩

theorem Respects.field (f : Respects D W E F) (a : Field D E) : Field D F := by
  obtain ⟨L,h,b,x⟩ := a.attached
  refine ⟨a.op,?_,L,h,b,?_⟩
  · intro i
    obtain ⟨G,g⟩ := f i
    rw [← g.image]
    exact (a.comp i).image G.continuous
  intro i
  obtain ⟨G,g⟩ := f i
  have v : Move L (E i) (F i) (closure (⋃₀ W i)) G :=
    ⟨g.approx,g.lift.mono h,fun y n => g.off y (fun u => n (h u)),g.image,g.fix⟩
  exact v.attached (x i)

def Apart {ι : Type*} (W : ι → Set (Set Z)) (E : ι → Set Z) :=
  ∀ i, ∀ V ∈ W i, Disjoint (E i) V

theorem Respects.apart (f : Respects D W E F) (a : Apart W E) : Apart W F := by
  intro i V v
  obtain ⟨G,g⟩ := f i
  apply disjoint_left.mpr
  intro x h s
  exact disjoint_left.mp (a i _ v)
    (g.protect _ h (subset_closure (subset_sUnion_of_mem v s))).1 s

theorem common_side (a : Layout D R E W) (k : Apart W F)
    (x : u ∈ F i) (r : R i j) (y : u ∈ F j) :
    u ∈ closure (⋃₀ W i) ∧ u ∈ closure (⋃₀ W j) := by
  obtain ⟨V,v,w,l⟩ := a.facing i j r
  have p : u ∈ closure V := not_not.mp (disjoint_left.mp (k _ _ w) y)
  have q : u ∈ closure (opposite V) := by rw [l]; exact disjoint_left.mp (k _ _ v) x
  exact ⟨closure_mono (subset_sUnion_of_mem v) p,closure_mono (subset_sUnion_of_mem w) q⟩

theorem Respects.fewer (f : Respects D W F H) (a : Layout D R E W) (k : Apart W F) (u : Z) :
    active R H u ⊆ active R F u := by
  rintro i ⟨x,j,r,y⟩
  obtain ⟨p,q⟩ := common_side a (f.apart k) x r y
  obtain ⟨_,b⟩ := f i
  obtain ⟨_,c⟩ := f j
  exact ⟨(b.protect _ x p).1,j,r,(c.protect _ y q).1⟩

theorem Respects.cover (f : Respects D W E F) (a : Layout D R E W)
    (t : sparse D T R E) (i : ι) : (F i ∩ closure (⋃₀ W i)) ∩ D ⊆ T := by
  obtain ⟨G,g⟩ := f i
  rintro x ⟨⟨h,k⟩,m⟩
  exact a.cover t i ⟨⟨(g.protect _ h k).1,k⟩,m⟩

end
end Tame.Clear
end

/-! ## Intrexagon.BandDrop -/
section

/-!
# Losing an entire conflicting band in a persistent neighborhood
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {ι : Type*} {R : ι → ι → Prop} {D T K V B : Set Z} {u : Z} {E F H : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι} {G : Z ≃ₜ Z}
variable {O : Set Z} {ρ : ℝ}

theorem Respects.one [DecidableEq ι] (i : ι) (g : Move D (F i) B (closure (⋃₀ W i)) G) :
    Respects D W F (Function.update F i B) := by
  classical
  intro j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨_,g⟩
  rw [Function.update_of_ne h]
  exact ⟨_,Move.refl _ _ _⟩

theorem Respects.single (f : Respects D W E F) (a : Layout D R E W)
    (g : Move D (F i) B (closure (⋃₀ W i)) G)
    (b : ∀ x ∈ O, x ∈ B → x ∉ closure (⋃₀ W i)) :
    ∃ H, Respects D W F H ∧ ∀ x ∈ O, i ∉ active R H x := by
  classical
  have h := Respects.one i g
  refine ⟨_,h,?_⟩
  rintro x mx ⟨m,j,r,z⟩
  have l := (common_side a ((f.trans h).apart a.avoids) m r z).1
  rw [Function.update_self] at m
  exact b x mx m l

theorem Respects.exclude (f : Respects D W E F) (a : Layout D R E W)
    (d : Field D E) (t : sparse D T R E)
    (p : 0 < ρ) (sub : ball u ρ ⊆ D)
    (localize : ball u ρ ∩ closure (⋃₀ W i) ⊆ closure (⋃₀ contacts E W u i))
    (b : Window (⋃₀ contacts E W u i) (closure (⋃₀ contacts E W u i)) T B (ball u ρ) u) :
    ∃ H, Respects D W F H ∧ ∀ x ∈ B, i ∉ active R H x := by
  have c := f.field d
  have inc : ⋃₀ contacts E W u i ⊆ ⋃₀ W i := sUnion_mono (fun _ m => m.1)
  have avoid : Disjoint (F i) (⋃₀ contacts E W u i) :=
    disjoint_sUnion_right.mpr fun _ h => f.apart a.avoids i _ h.1
  have r := f.cover a t i
  obtain ⟨G,h⟩ := b.tight (c.comp i).isClosed avoid (c.small i p sub)
    (Subset.trans (inter_subset_inter (inter_subset_inter Subset.rfl (closure_mono inc)) sub) r)
  have stays {x} (v : x ∈ ball u ρ) : G x ∈ ball u ρ := by
    by_contra n
    exact n ((G.injective (h.off _ n).here).symm ▸ v)
  have g : Move D (F i) (G '' F i) (closure (⋃₀ W i)) G := by
    have w : Tip.Supported G u ρ := fun x n => (h.off x (not_lt.mpr n)).here
    refine ⟨h.approx,(lift_ball h.approx p w).mono sub,fun x n => h.off x (fun y => n (sub y)),rfl,?_⟩
    intro x m w
    by_cases z : x ∈ ball u ρ
    · exact (h.remain x m (localize ⟨stays z,w⟩)).2
    exact h.off x z
  apply f.single a g
  intro x m y z
  obtain ⟨_,_,_,_,k⟩ := b.gate
  exact (h.fewer ⟨y,localize ⟨(k m).1,z⟩⟩).2 m

theorem Layout.loses [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E)
    (m : u ∈ D) (n : (active R E u).Nonempty) :
    ∃ i ∈ active R E u, ∃ B ∈ 𝓝 u, ∀ F, Respects D W E F →
      ∃ H, Respects D W F H ∧ ∀ x ∈ B, i ∉ active R H x := by
  obtain ⟨i,y,g⟩ := a.eligible d q t m n
  obtain ⟨r,p,z⟩ := Metric.mem_nhds_iff.mp (inter_mem (d.op.mem_nhds m) (a.buffer y.1))
  obtain ⟨B,b⟩ := g r p
  refine ⟨i,y,B,b.nb,fun _ f => f.exclude a d t p (fun _ v => (z v).1) ?_ b⟩
  rintro x ⟨w,k⟩
  rw [(a.finite i).closure_sUnion] at k
  obtain ⟨V,v,l⟩ := mem_iUnion₂.mp k
  exact closure_mono (subset_sUnion_of_mem ((z w).2 V v l)) l

def Limited {ι : Type*} (R : ι → ι → Prop) (E : ι → Set Z) (K : Set Z) (n : ℕ) :=
  ∀ x ∈ K, (active R E x).ncard ≤ n

def Round {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (E : ι → Set Z)
    (W : ι → Set (Set Z)) (K : Set Z) (n : ℕ) :=
  ∀ F, Respects D W E F → ∃ H, Respects D W F H ∧ Limited R H K n

theorem Layout.nearby [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E)
    (m : u ∈ D) {n : ℕ} (h : (active R E u).ncard ≤ n+1) :
    ∃ B ∈ 𝓝 u, Round D R E W B n := by
  let A := {x | active R E x ⊆ active R E u}
  have r : A ∈ 𝓝 u := d.upper u R
  rcases (active R E u).eq_empty_or_nonempty with b|b
  · refine ⟨A,r,fun F f => ⟨F,Respects.refl _ _ _,?_⟩⟩
    intro x mx
    have k := (f.fewer a a.avoids x).trans mx
    rw [b,subset_empty_iff] at k
    simp [k]
  obtain ⟨i,y,B,c,g⟩ := a.loses d q t m b
  refine ⟨A ∩ B,inter_mem r c,?_⟩
  intro F f
  obtain ⟨H,j,v⟩ := g F f
  refine ⟨H,j,?_⟩
  intro x mx
  have sub : active R H x ⊂ active R E u :=
    ⟨((f.trans j).fewer a a.avoids x).trans mx.1,fun z => v x mx.2 (z y)⟩
  exact Nat.le_of_lt_succ ((ncard_lt_ncard sub).trans_le h)

theorem Layout.round [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E) (k : IsCompact K)
    (s : K ⊆ D) {n : ℕ} (h : Limited R E K (n+1)) :
    Round D R E W K n := by
  apply k.induction_on (p := fun Z => Round D R E W Z n)
  · exact fun F _ => ⟨F,Respects.refl _ _ _,fun _ m => (notMem_empty _ m).elim⟩
  · intro A B sub r F f
    obtain ⟨H,g,v⟩ := r F f
    exact ⟨H,g,fun _ m => v _ (sub m)⟩
  · intro A B ra rb F f
    obtain ⟨G,g,u⟩ := ra F f
    obtain ⟨H,b,v⟩ := rb G (f.trans g)
    refine ⟨H,g.trans b,?_⟩
    intro x m
    rcases m with m|m
    · exact (ncard_le_ncard (b.fewer a ((f.trans g).apart a.avoids) x)).trans (u _ m)
    exact v _ m
  · intro x m
    obtain ⟨A,l,y⟩ := a.nearby d q t (s m) (h _ m)
    exact ⟨A,mem_nhdsWithin_of_mem_nhds l,y⟩

theorem Layout.reduce [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E) (k : IsCompact K)
    (s : K ⊆ D) {n : ℕ} (h : Limited R E K (n+1)) :
    ∃ F, Respects D W E F ∧ Limited R F K n :=
  a.round d q t k s h E (Respects.refl _ _ _)

end
end Tame.Clear
end

/-! ## Intrexagon.BandRounds -/
section

/-!
# Iteration under retightening and preservation of surviving contacts
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Advance {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (E F : ι → Set Z) : Prop where
  fewer : ∀ x, active R F x ⊆ active R E x
  move : ∀ i, ∃ G, Move D (E i) (F i) {x | i ∈ active R F x} G

def Renewable {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (P : (ι → Set Z) → Prop) :=
  ∀ E, Field D E → P E → ∃ W, Layout D R E W ∧ ∀ F, Respects D W E F → P F

variable {ι : Type*} {R : ι → ι → Prop} {D T K : Set Z} {u : Z} {E F H : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι} {G M : Z ≃ₜ Z}
variable {P : (ι → Set Z) → Prop}

theorem Advance.refl (D : Set Z) (R : ι → ι → Prop) (E : ι → Set Z) : Advance D R E E :=
  ⟨fun _ => Subset.rfl,fun _ => ⟨_,Move.refl _ _ _⟩⟩

theorem Advance.trans (a : Advance D R E F) (b : Advance D R F H) : Advance D R E H := by
  refine ⟨fun x => (b.fewer x).trans (a.fewer x),?_⟩
  intro i
  obtain ⟨G,g⟩ := a.move i
  obtain ⟨M,h⟩ := b.move i
  exact ⟨_,(g.restrict (fun x t => b.fewer x t)).trans h⟩

theorem Advance.sparse (a : Advance D R E F) (t : sparse D T R E) : sparse D T R F :=
  fun x m n => t x m (n.mono (a.fewer x))

theorem Respects.advance (f : Respects D W E F) (a : Layout D R E W) : Advance D R E F := by
  refine ⟨f.fewer a a.avoids,?_⟩
  intro i
  obtain ⟨G,g⟩ := f i
  refine ⟨G,g.restrict ?_⟩
  rintro x ⟨m,j,r,z⟩
  exact (common_side a (f.apart a.avoids) m r z).1

theorem Renewable.run [Finite ι] (w : Renewable D R P)
    (q : Graph.Thin T) (k : IsCompact K) (s : K ⊆ D) (d : Field D E)
    (t : sparse D T R E) (h : P E) {n : ℕ} (l : Limited R E K n) :
    ∃ F, Advance D R E F ∧ P F ∧ ∀ x ∈ K, active R F x = ∅ := by
  induction n generalizing E with
  | zero =>
    exact ⟨E,Advance.refl _ _ _,h,fun x m => (ncard_eq_zero).mp (Nat.eq_zero_of_le_zero (l x m))⟩
  | succ n ih =>
    obtain ⟨W,a,j⟩ := w _ d h
    obtain ⟨F,f,b⟩ := a.reduce d q t k s l
    have v := f.advance a
    obtain ⟨H,c,r,y⟩ := ih (f.field d) (v.sparse t) (j F f) b
    exact ⟨H,v.trans c,r,y⟩

theorem Renewable.clear [Finite ι] (w : Renewable D R P)
    (q : Graph.Thin T) (k : IsCompact K) (s : K ⊆ D) (d : Field D E)
    (t : sparse D T R E) (h : P E) :
    ∃ F, Advance D R E F ∧ P F ∧ ∀ i j, R i j → Disjoint (F i ∩ F j) K := by
  obtain ⟨F,v,z,b⟩ := w.run q k s d t h (n := Nat.card ι) (fun _ _ => ncard_le_card _)
  refine ⟨F,v,z,?_⟩
  intro i j r
  apply disjoint_left.mpr
  rintro x ⟨m,y⟩ n
  have u : i ∈ active R F x := ⟨m,j,r,y⟩
  rw [b x n] at u
  exact u

end
end Tame.Clear
end

/-! ## Intrexagon.GraphWall -/
section

/-!
# Tight graph separators as pairs of open sides
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def flatten (g : ℝ → ℝ) (c : Continuous g) : Z ≃ₜ Z where
  toFun z := (z.1,z.2 - g z.1)
  invFun z := (z.1,z.2 + g z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A barrier keeping A on one side and meeting A only where B is also present. -/
structure Face (A B U V : Set Z) : Prop where
  dual : opposite U = V
  co : closure V = Uᶜ
  safe : Disjoint A U
  edge : ∀ x ∈ A, x ∈ closure U → Side U x ∧ x ∈ B ∧ x ∈ closure V

structure Wall (A B : Set Z) (J : Z ≃ₜ Z) (M : ℝ) (U V : Set Z) : Prop where
  front : Face A B U V
  back : Face B A V U
  reuse : ∀ A' B', Disjoint A' U → Disjoint B' V → Cone (J '' A') (J '' B') M

variable {A B U V : Set Z} {J : Z ≃ₜ Z} {g : ℝ → ℝ} {m M : ℝ}

theorem wall (h : Tight (J '' A) (J '' B) M g) :
    ∃ U V, Wall A B J M U V := by
  let L := J.trans (flatten g (h.bound.cont h.pos))
  let U := L ⁻¹' above
  let V := L ⁻¹' below
  have e (x : Z) : (L x).2 = (J x).2 - g (J x).1 := rfl
  have u (x : Z) : x ∈ U ↔ g (J x).1 < (J x).2 := by change 0 < (L x).2 ↔ _; rw [e,sub_pos]
  have v (x : Z) : x ∈ V ↔ (J x).2 < g (J x).1 := by change (L x).2 < 0 ↔ _; rw [e,sub_neg]
  have a : closure U = Vᶜ := by unfold U V; rw [← L.preimage_closure,closure_above]; rfl
  have b : closure V = Uᶜ := by unfold U V; rw [← L.preimage_closure,closure_below]; rfl
  have p (x) (m : x ∈ A) : (J x).2 ≤ g (J x).1 := h.lower _ (mem_image_of_mem J m)
  have q (x) (m : x ∈ B) : g (J x).1 ≤ (J x).2 := h.upper _ (mem_image_of_mem J m)
  have za : Disjoint A U := disjoint_left.mpr fun x m y => (p _ m).not_gt ((u x).mp y)
  have zb : Disjoint B V := disjoint_left.mpr fun x m y => (q _ m).not_gt ((v x).mp y)
  have eq (x : Z) (z : g (J x).1 = (J x).2) : x ∈ A ↔ x ∈ B := by
    simpa only [J.injective.mem_set_image] using h.equal _ z
  refine ⟨U,V,⟨by simp [opposite,a],b,za,?_⟩,
    ⟨by simp [opposite,b],a,zb,?_⟩,?_⟩
  · intro x m r
    rw [a,mem_compl_iff,v] at r
    have z := le_antisymm (not_lt.mp r) (p x m)
    exact ⟨(up_side (show (L x).2 = 0 by rw [e,z,sub_self])).pull,
      (eq _ z).mp m,by rw [b]; exact disjoint_left.mp za m⟩
  · intro x m r
    rw [b,mem_compl_iff,u] at r
    have z := le_antisymm (q x m) (not_lt.mp r)
    exact ⟨(down_side (show (L x).2 = 0 by rw [e,z,sub_self])).pull,
      (eq _ z).mpr m,by rw [a]; exact disjoint_left.mp zb m⟩
  rintro A' B' c d _ ⟨x,x0,rfl⟩ _ ⟨y,y0,rfl⟩
  have l : (J x).2 ≤ g (J x).1 :=
    le_of_not_gt fun k => disjoint_left.mp c x0 ((u x).mpr k)
  have r : g (J y).1 ≤ (J y).2 :=
    le_of_not_gt fun k => disjoint_left.mp d y0 ((v y).mpr k)
  exact (sub_le_sub l r).trans (h.bound _ _)

end
end Tame.Clear
end

/-! ## Intrexagon.BandLayout -/
section

/-! Each ordered pair of bands needs just one cone. Tighten it by any
strict increase of slope. A motion respecting both open sides gives
a cone for the next round, so no advance slope budget is necessary. -/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section
variable {ι : Type*}

def links (R : ι → ι → Prop) (i j : ι) := R i j ∨ R j i

def valid (R : ι → ι → Prop) (E : ι → Set Z) :=
  ∀ i j, R i j → (E i).Nonempty ∧ (E j).Nonempty ∧
    ∃ (J : Z ≃ₜ Z) (m : ℝ), 0 ≤ m ∧ Cone (J '' E i) (J '' E j) m

theorem renew [Finite ι] (D : Set Z) (R : ι → ι → Prop) :
    Renewable D (links R) (valid R) := by
  intro E f h
  have sep (i j : ι) (r : R i j) : ∃ U V, Face (E i) (E j) U V ∧ Face (E j) (E i) V U ∧
      ∀ A B, Disjoint A U → Disjoint B V →
        ∃ (J : Z ≃ₜ Z) (m : ℝ), 0 ≤ m ∧ Cone (J '' A) (J '' B) m := by
    obtain ⟨a,b,J,m,p,c⟩ := h i j r
    obtain ⟨g,t⟩ := c.tight p (lt_add_one _) ((f.comp i).image J.continuous)
      ((f.comp j).image J.continuous) (a.image _) (b.image _)
    obtain ⟨U,V,w⟩ := wall t
    exact ⟨U,V,w.front,w.back,fun a b l r =>
      ⟨J,m+1,p.trans (lt_add_one _).le,w.reuse a b l r⟩⟩
  choose! U V w using sep
  let W (i : ι) := U i '' {j | R i j} ∪ (fun j => V j i) '' {j | R j i}
  have left {i j} (r : R i j) : U i j ∈ W i := Or.inl ⟨j,r,rfl⟩
  have right {i j} (r : R i j) : V i j ∈ W j := Or.inr ⟨i,r,rfl⟩
  have a : Layout D (links R) E W := by
    constructor
    · exact fun _ => ((toFinite _).image _).union ((toFinite _).image _)
    · rintro i _ (⟨j,r,rfl⟩|⟨j,r,rfl⟩)
      · exact (w i j r).1.safe
      exact (w j i r).2.1.safe
    · rintro i j (r|r)
      · have c := (w i j r).1
        exact ⟨_,left r,by rw [c.dual]; exact ⟨right r,c.co⟩⟩
      have c := (w j i r).2.1
      exact ⟨_,right r,by rw [c.dual]; exact ⟨left r,c.co⟩⟩
    rintro i _ (⟨j,r,rfl⟩|⟨j,r,rfl⟩) x _ m n
    · have c := (w i j r).1
      obtain ⟨p,q,l⟩ := c.edge x m n
      rw [c.dual]
      exact ⟨p,j,.inl r,q,right r,l⟩
    have c := (w j i r).2.1
    obtain ⟨p,q,l⟩ := c.edge x m n
    rw [c.dual]
    exact ⟨p,j,.inr r,q,left r,l⟩
  refine ⟨W,a,?_⟩
  intro F g i j r
  have live (i) (z : (E i).Nonempty) : (F i).Nonempty := by
    obtain ⟨G,b⟩ := g i
    rw [← b.image]
    exact z.image _
  have safe := g.apart a.avoids
  exact ⟨live i (h i j r).1,live j (h i j r).2.1,
    (w i j r).2.2 _ _ (safe i _ (left r)) (safe j _ (right r))⟩

end
end Tame.Clear
end

/-! ## Intrexagon.FiniteRooms -/
section

/-!
# Placing a finite family of ambient motions in disjoint regions
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {ι : Type*} {S : ι → Set Strip} {M : ι → Strip ≃ₜ Strip}

theorem place_on (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (off : ∀ i x, x ∉ S i → M i x = x) (ap : ∀ i, PL.Made (M i))
    {I : Set ι} (fin : I.Finite) :
    ∃ G : Strip ≃ₜ Strip, PL.Made G ∧
      (∀ i ∈ I, ∀ x ∈ S i, G x = M i x) ∧
      (∀ x, (∀ i ∈ I, x ∉ S i) → G x = x) := by
  classical
  induction I, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun _ h => (notMem_empty _ h).elim,fun _ _ => rfl⟩
  | @insert i I fresh _ ih =>
    obtain ⟨G,g,on,fix⟩ := ih
    refine ⟨G.trans (M i),g.trans (ap _),?_,?_⟩
    · rintro j (rfl|h) x m
      · rw [Homeomorph.trans_apply,fix x (fun k a t =>
          disjoint_left.mp (dis (show j ≠ k from fun e => fresh (e ▸ a))) m t)]
      rw [Homeomorph.trans_apply,on j h _ m]
      exact off _ _ (disjoint_left.mp (dis (show j ≠ i from fun e => fresh (e ▸ h)))
        (region_preserved (off j) m))
    intro x n
    rw [Homeomorph.trans_apply,fix _ (fun j a => n j (Or.inr a)),off _ _ (n i (mem_insert _ _))]

theorem place [Finite ι] (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (off : ∀ i x, x ∉ S i → M i x = x) (ap : ∀ i, PL.Made (M i)) :
    ∃ G : Strip ≃ₜ Strip, PL.Made G ∧
      (∀ i, ∀ x ∈ S i, G x = M i x) ∧
      (∀ x, (∀ i, x ∉ S i) → G x = x) := by
  simpa using place_on dis off ap (Set.finite_univ : (Set.univ : Set ι).Finite)

end
end Tame.Clear
end

/-! ## Intrexagon.StageProfiles -/
section

/-!
# Realizing disjoint height profiles on the same planar patch
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Profile (ι : Type*) where
  gate : ι → ℝ → ℝ
  cont : ∀ i, Continuous (gate i)
  bound : ∀ i z, gate i z ∈ Icc (0:ℝ) 1
  dis : ∀ i j, i ≠ j → ∀ z, gate i z ≠ 0 → gate j z = 0

/-- The homeomorphism preserves heights everywhere and acts exactly by
the selected plane motion on each plateau. -/
structure Placed {ι : Type*} (D : Set Z) (h : Profile ι) (G : ι → Z ≃ₜ Z)
    (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  outside : ∀ x, x.2 ∉ D → M x = x
  quiet : ∀ x, (∀ i, h.gate i x.1 = 0) → M x = x
  plateau : ∀ i x, h.gate i x.1 = 1 → (M x).2 = G i x.2

variable {ι : Type*} {D : Set Z} {h : Profile ι} {G : ι → Z ≃ₜ Z} {M : Strip ≃ₜ Strip}
  {x : Strip}

theorem Profile.place [Finite ι] (h : Profile ι) (p : ∀ i, Liftable D (G i)) :
    ∃ M, Placed D h G M := by
  choose H a z e v w using fun i => p i (h.gate i) (h.cont i) (h.bound i)
  let S (i) := {x : Strip | h.gate i x.1 ≠ 0}
  have dis : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun i j n => disjoint_left.mpr fun _ m b => b (h.dis _ _ n _ m)
  obtain ⟨M,t,on,off⟩ := Clear.place dis (fun i x n => e i x (not_not.mp n)) a
  have fix (x) (m : ∀ i, h.gate i x.1 = 0) : M x = x := off x (fun i n => n (m i))
  refine ⟨M,t,?_,?_,fix,?_⟩
  · intro x
    by_cases k : ∀ i, h.gate i x.1 = 0
    · rw [fix x k]
    obtain ⟨i,l⟩ := not_forall.mp k
    rw [on _ _ (show x ∈ S i from l),z]
  · intro x n
    by_cases k : ∀ i, h.gate i x.1 = 0
    · exact fix x k
    obtain ⟨i,l⟩ := not_forall.mp k
    rw [on _ _ (show x ∈ S i from l),v i x n]
  intro i x m
  rw [on i x (show x ∈ S i from m.trans_ne one_ne_zero),w i x m]

theorem stays_in_patch (off : ∀ x : Strip, x.2 ∉ D → M x = x) : (M x).2 ∈ D ↔ x.2 ∈ D := by
  constructor
  · intro m
    exact by_contra fun z => z (by rwa [off _ z] at m)
  intro m
  by_contra n
  exact n (by rw [M.injective (off _ n)]; exact m)

theorem Placed.safe (p : Placed D h G M) {F : Set Strip}
    (h0 : ∀ x ∈ F, x.2 ∈ D → ∀ i, h.gate i x.1 = 0) : EqOn M id F := by
  intro x m
  by_cases a : x.2 ∈ D
  · exact p.quiet x (h0 _ m a)
  exact p.outside _ a

end
end Tame.Clear
end

/-! ## Intrexagon.Sweep -/
section

/-!
# A horizontal motion with a prescribed objective on a patch
-/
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

/-! ## Intrexagon.BandStage -/
section

/-!
# From planar band data to actual ambient clearing
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Missing (f : ℝ → Strip) (J : Z ≃ₜ Z) (m s t : ℝ) :=
  (J (f s).2).2 - (J (f t).2).2 ≤ m * |(J (f s).2).1 - (J (f t).2).1|

def Regime (f : ℝ → Strip) (R : ℝ → ℝ → Prop) (A B : Set ℝ) :=
  (∀ s ∈ A, ∀ t ∈ B, ¬ R s t) ∨
    ∃ J m, 0 ≤ m ∧ ∀ s ∈ A, ∀ t ∈ B, R s t ∧ Missing f J m s t

def Needed {ι : Type*} (R : ℝ → ℝ → Prop) (A : ι → Set ℝ) (i j : ι) :=
  ∃ s ∈ A i, ∃ t ∈ A j, R s t

structure Stage {ι : Type*} (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop)
    (F : Set Strip) (O : Set Z) (A : ι → Set ℝ) (h : Profile ι) : Prop where
  spatial : Field O (fun i => Tip.shadow f (A i))
  comparisons : ∀ i j, Regime f R (A i) (A j)
  sub : ∀ i, A i ⊆ I
  locate : ∀ s ∈ I, (f s).2 ∈ O → ∃ i, s ∈ A i ∧ ∀ᶠ t in 𝓝[I] s, h.gate i (f t).1 = 1
  safe : ∀ x ∈ F, x.2 ∈ O → ∀ i, h.gate i x.1 = 0

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D K O T : Set Z}
  {s t : ℝ} {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {ι : Type*} {A : ι → Set ℝ} {h : Profile ι}
  {G : ι → Z ≃ₜ Z} {E : ι → Set Z} {i j : ι}

theorem Stage.valid (a : Stage f I R F O A h) :
    valid (Needed R A) (fun i => Tip.shadow f (A i)) := by
  rintro i j ⟨s,h,t,k,r⟩
  rcases a.comparisons i j with n|⟨J,m,p,b⟩
  · exact (n _ h _ k r).elim
  refine ⟨⟨(f s).2,s,h,rfl⟩,⟨(f t).2,t,k,rfl⟩,J,m,p,?_⟩
  rintro _ ⟨_,⟨x,mx,rfl⟩,rfl⟩ _ ⟨_,⟨y,my,rfl⟩,rfl⟩
  exact (b x mx y my).2

theorem Stage.necessary (a : Stage f I R F O A h)
    (i j) (r : links (Needed R A) i j) (s) (ms : s ∈ A i) (t) (mt : t ∈ A j) :
    R s t ∨ R t s := by
  have all {i j s t} (r : Needed R A i j) (hs : s ∈ A i) (ht : t ∈ A j) : R s t := by
    rcases a.comparisons i j with n|⟨_,_,_,b⟩
    · obtain ⟨_,x,_,y,z⟩ := r
      exact (n _ x _ y z).elim
    exact (b s hs t ht).1
  exact r.imp (fun w => all w ms mt) (fun w => all w mt ms)

theorem Stage.sparse (a : Stage f I R F O A h)
    (t : ∀ i j, ∀ s ∈ A i, ∀ v ∈ A j, R s v → ∀ x, (f s).2 = x → (f v).2 = x → x ∈ T) :
    sparse D T (links (Needed R A)) (fun i => Tip.shadow f (A i)) := by
  rintro x _ ⟨i,⟨s,ms,e⟩,j,r,y,mj,b⟩
  rcases a.necessary i j r _ ms _ mj with w|w
  · exact t i j s ms y mj w x e b
  exact t j i y mj s ms w x b e

theorem Stage.chart (a : Stage f I R F O A h) (d : D ⊆ O) (p : Placed D h G M)
    (m : s ∈ I) (z : (f s).2 ∈ D) : localChart f I M s := by
  obtain ⟨i,_,y⟩ := a.locate s m (d z)
  exact ⟨G i,y.mono fun _ w => p.plateau _ _ w⟩

theorem Stage.result (a : Stage f I R F O A h) (d : D ⊆ O) (k : K ⊆ D)
    (g : ∀ i, Move D (Tip.shadow f (A i)) (E i) {x | i ∈ active (links (Needed R A)) E x} (G i))
    (off : ∀ i j, links (Needed R A) i j → Disjoint (E i ∩ E j) K) (p : Placed D h G M) :
    Sweep f I R F D K M := by
  refine ⟨p.approx,p.height,p.safe (fun x m y => a.safe _ m (d y)),p.outside,fun _ => a.chart d p,?_⟩
  intro s ms t mt r e
  have eq : (f s).2 ∈ D ↔ (f t).2 ∈ D := by rw [← stays_in_patch p.outside,e,stays_in_patch p.outside]
  by_cases z : (f s).2 ∈ D
  · obtain ⟨i,l,u⟩ := a.locate s ms (d z)
    obtain ⟨j,y,w⟩ := a.locate t mt (d (eq.mp z))
    have ij : links (Needed R A) i j := Or.inl ⟨s,l,t,y,r⟩
    have si := p.plateau i (f s) (u.self_of_nhdsWithin ms)
    have tj := p.plateau j (f t) (w.self_of_nhdsWithin mt)
    have vi : (f s).2 ∈ Tip.shadow f (A i) := ⟨s,l,rfl⟩
    have vj : (f t).2 ∈ Tip.shadow f (A j) := ⟨t,y,rfl⟩
    have mi : G i (f s).2 ∈ E i := (g i).image ▸ mem_image_of_mem _ vi
    have mj : G j (f t).2 ∈ E j := (g j).image ▸ mem_image_of_mem _ vj
    have b := si.symm.trans (e.trans tj)
    have mj' : G i (f s).2 ∈ E j := by rwa [b]
    have mi' : G j (f t).2 ∈ E i := by rwa [← b]
    have x := ((g i).fix _ vi ⟨mi,j,ij,mj'⟩).here
    have z' := ((g j).fix _ vj ⟨mj,i,Or.symm ij,mi'⟩).here
    exact ⟨Prod.ext (p.height _) (si.trans x),Prod.ext (p.height _) (tj.trans z'),
      fun o => disjoint_left.mp (off _ _ ij) ⟨mi,mj'⟩ (by rwa [x])⟩
  exact ⟨p.outside _ z,p.outside _ (fun h => z (eq.mpr h)),fun v => z (k v)⟩

theorem Stage.sweep [Finite ι] (a : Stage f I R F O A h)
    (q : Graph.Thin (bad f I R))
    (k : IsCompact K) (s : K ⊆ D) (o : IsOpen D) (d : D ⊆ O) :
    ∃ M, Sweep f I R F D K M := by
  obtain ⟨E,v,_,n⟩ := (renew D (Needed R A)).clear q k s (a.spatial.restrict d o)
    (a.sparse fun i j s m t n r _ e w => ⟨s,a.sub i m,t,a.sub j n,r,e,w⟩) a.valid
  choose G g using v.move
  obtain ⟨M,p⟩ := h.place (fun i => (g i).lift)
  exact ⟨M,a.result d s g n p⟩

end
end Tame.Clear
end

/-! ## Intrexagon.DustPartition -/
section

/-!
# Disjoint compact refinements on totally disconnected compact sets
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {X : Type} [MetricSpace X] {L : Set X}
  {ι : Type} {Y : Type} {U : Y → Set X}

theorem pieces (c : IsCompact L) (q : IsTotallyDisconnected L)
    (op : ∀ y, IsOpen (U y)) (cover : ∀ x ∈ L, ∃ y, x ∈ U y) :
    ∃ ι : Type, Finite ι ∧ ∃ (A : ι → Set X) (p : ι → Y),
      (∀ i, IsCompact (A i) ∧ (A i).Nonempty ∧ A i ⊆ L ∧ A i ⊆ U (p i)) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧ L ⊆ ⋃ i, A i := by
  let _ := isCompact_iff_compactSpace.mp c
  let _ := totallyDisconnectedSpace_subtype_iff.mpr q
  obtain ⟨p,h,fit⟩ := Continuation.clopen_choice (U := fun y => (Subtype.val : L → X) ⁻¹' U y)
    (fun x => by
      obtain ⟨y,hy⟩ := cover _ x.property
      exact ⟨y,exists_isClopen_mem_of_isOpen ((op y).preimage continuous_subtype_val) hy⟩)
  refine ⟨range p,h.range_finite.to_subtype,fun i => Subtype.val '' {x | p x = i.val},
    Subtype.val,?_,?_,?_⟩
  · rintro ⟨_,x,rfl⟩
    refine ⟨(h.isClopen_fiber _).isClosed.isCompact.image continuous_subtype_val,
      ⟨_,x,rfl,rfl⟩,image_subset_iff.mpr (fun z _ => z.property),image_subset_iff.mpr ?_⟩
    intro y e
    change p y = p x at e
    change y.val ∈ U (p x)
    rw [← e]
    exact fit _
  · intro i j ne
    exact disjoint_image_of_injective Subtype.val_injective
      (disjoint_left.mpr fun _ a b => ne (Subtype.ext (a.symm.trans b)))
  exact fun x m => mem_iUnion.mpr ⟨⟨_,mem_range_self (⟨x,m⟩ : L)⟩,(⟨x,m⟩ : L),rfl,rfl⟩

theorem open_parts [Countable ι] {A V : ι → Set X}
    (c : ∀ i, IsClosed (A i)) (o : ∀ i, IsOpen (V i)) (h : ∀ i, A i ⊆ V i)
    (d : ∀ i j, i ≠ j → Disjoint (A i) (V j)) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i) ∧ A i ⊆ W i ∧ closure (W i) ⊆ V i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  obtain ⟨n,k⟩ := Countable.exists_injective_nat ι
  choose P op a s using fun i => normal_exists_closure_subset (c i) (o i) (h i)
  let L (i) := n ⁻¹' Iio (n i)
  let W (i) := P i \ ⋃ j ∈ L i, closure (P j)
  have q {i j} (lt : n i < n j) : Disjoint (W i) (W j) :=
    disjoint_left.mpr fun _ y z => z.2 (mem_iUnion₂.mpr ⟨i,lt,subset_closure y.1⟩)
  refine ⟨W,?_,fun i j ne => (lt_or_gt_of_ne (k.ne ne)).elim q (fun l => (q l).symm)⟩
  intro i
  have f : (L i).Finite := (finite_Iio _).preimage k.injOn
  refine ⟨(op i).sdiff (f.isClosed_biUnion fun _ _ => isClosed_closure),?_,
    (closure_mono sdiff_subset).trans (s _)⟩
  intro x m
  refine ⟨a i m,?_⟩
  intro b
  obtain ⟨j,p,t⟩ := mem_iUnion₂.mp b
  have l : n j < n i := p
  exact disjoint_left.mp (d i j (fun e => l.ne (congrArg n e.symm))) m (s j t)

theorem finite_rooms [Finite ι] {A V : ι → Set X}
    (c : ∀ i, IsClosed (A i)) (o : ∀ i, IsOpen (V i)) (h : ∀ i, A i ⊆ V i)
    (d : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i) ∧ A i ⊆ W i ∧ closure (W i) ⊆ V i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  obtain ⟨U,u,dis⟩ := Continuation.separate_closed c d
  choose W op sub bound using fun i => normal_exists_closure_subset (c i)
    ((o i).inter (u i).1) (subset_inter (h i) (u i).2)
  have inside (i) : W i ⊆ U i := subset_closure.trans ((bound i).trans inter_subset_right)
  exact ⟨W,fun i => ⟨op i,sub i,(bound i).trans inter_subset_left⟩,
    fun i j ne => (dis ne).mono (inside i) (inside j)⟩

end
end Tame.Clear
end

/-! ## Intrexagon.HeightRooms -/
section

/-!
# Height cutoffs for disjoint sets of visits on a free fiber
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Free (f : ℝ → Strip) (I : Set ℝ) (F : Set Strip) (u : Z) :=
  ∀ s ∈ visits f I u, f s ∉ F

variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {O : Set Z} {s t : ℝ} {u : Z} {x : Strip}
variable {ι : Type} {B : ι → Set ℝ}

theorem visits_compact (k : IsCompact I) (c : ContinuousOn f I) (u : Z) :
    IsCompact (visits f I u) :=
  k.of_isClosed_subset (c.snd.preimage_isClosed_of_isClosed k.isClosed isClosed_singleton)
    (fun _ m => m.1)

theorem plateau {A V : Set ℝ} (c : IsClosed A) (o : IsOpen V) (h : A ⊆ V) :
    ∃ p : ℝ → ℝ, Continuous p ∧ (∀ x, p x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∉ V, p x = 0) ∧ ∀ x ∈ A, ∀ᶠ y in 𝓝 x, p y = 1 := by
  obtain ⟨B,b,a,d⟩ := normal_exists_closure_subset c o h
  obtain ⟨p,z,w,m⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl isClosed_closure
    (disjoint_left.mpr (fun _ n y => n (d y)))
  refine ⟨p,p.continuous,m,fun _ y => z y,?_⟩
  intro x y
  filter_upwards [b.mem_nhds (a y)] with t k using w (subset_closure k)

theorem free_profile [Finite ι] (c : ContinuousOn f I) (j : InjOn f I)
    (cf : IsClosed F) (free : Free f I F u)
    (cp : ∀ i, IsCompact (B i)) (sub : ∀ i, B i ⊆ visits f I u)
    (dis : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ h : Profile ι, ∃ O ∈ 𝓝 u, (∀ x ∈ F, x.2 ∈ O → ∀ i, h.gate i x.1 = 0) ∧
      ∀ i, ∀ s ∈ B i, ∀ᶠ t in 𝓝[I] s, h.gate i (f t).1 = 1 := by
  let H (i) := (fun s => (f s).1) '' B i
  have k (i) : IsCompact (H i) :=
    (cp i).image_of_continuousOn (c.fst.mono (fun _ m => (sub i m).1))
  have d : Pairwise fun i j => Disjoint (H i) (H j) := by
    intro i l ne
    apply disjoint_image_image
    intro s m t n eq
    have z := j (sub i m).1 (sub l n).1 (Prod.ext eq ((sub i m).2.trans (sub l n).2.symm))
    exact disjoint_left.mp (dis ne) m (z.symm ▸ n)
  have good : (⋃ i, H i) ×ˢ {u} ⊆ Fᶜ := by
    rintro ⟨z,x⟩ ⟨y,mx⟩
    change x = u at mx
    subst x
    obtain ⟨i,s,m,h⟩ := mem_iUnion.mp y
    change (f s).1 = z at h
    obtain rfl := h
    exact (show ((f s).1,u) = f s from Prod.ext rfl (sub _ m).2.symm) ▸ free _ (sub _ m)
  obtain ⟨V,O,o,a,b,y,p⟩ := generalized_tube_lemma (isCompact_iUnion k) isCompact_singleton
    cf.isOpen_compl good
  obtain ⟨W,r,l⟩ := finite_rooms (fun i => (k i).isClosed) (fun _ => o)
    (fun i => (subset_iUnion H i).trans b) d
  choose g cg bound vanish full using fun i => plateau (k i).isClosed (r i).1 (r i).2.1
  have g0 (i) (z) (n : g i z ≠ 0) : z ∈ W i := by_contra fun h => n (vanish i z h)
  refine ⟨⟨g,cg,bound,fun i j e z n => vanish j z
    (disjoint_left.mp (l e) (g0 _ _ n))⟩,O,a.mem_nhds (y rfl),?_,?_⟩
  · intro x m t i
    exact vanish i _ fun q => p ⟨(r i).2.2 (subset_closure q),t⟩ m
  intro i s m
  exact (c.fst s (sub _ m).1).eventually (full i _ (mem_image_of_mem _ m))

end
end Tame.Clear
end

/-! ## Intrexagon.TraceGroups -/
section

/-!
# Enlarging compact groups of visits to nondegenerate connected traces
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {T : Set Z} {s t : ℝ} {u : Z}
  {x : Strip}
variable {a b : ℝ} {B : Set ℝ} {p : ℝ → Prop}

structure Trace (f : ℝ → Strip) (I B : Set ℝ) (p : ℝ → Prop) (u : Z) (A : Set ℝ) : Prop where
  compact : IsCompact A
  sub : A ⊆ I
  keep : ∀ s ∈ A, p s
  thick : ∀ s ∈ B, A ∈ 𝓝[I] s
  conn : IsConnected (Tip.shadow f A)
  other : ∃ v ∈ Tip.shadow f A, v ≠ u

theorem enlarge (l : a < b) (c : ContinuousOn f (Icc a b)) (q : Thin f (Icc a b) u)
    (k : IsCompact B) (n : B.Nonempty) (h : B ⊆ visits f (Icc a b) u)
    (w : ∀ s ∈ B, ∀ᶠ t in 𝓝[Icc a b] s, p t) :
    ∃ A, Trace f (Icc a b) B p u A := by
  let I := Icc a b
  choose L R lt sub m g using fun x : B => Tip.window l (h x.property).1 (w x x.property)
  let J (x) := Icc (L x) (R x)
  let U (x) := interior {s | s ∈ I → s ∈ J x}
  have card (x : B) : (x : ℝ) ∈ U x :=
    mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (m x))
  obtain ⟨r,v⟩ := k.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun t y => mem_iUnion.mpr ⟨⟨t,y⟩,card _⟩)
  let A := ⋃ i : r, J i.val
  have thick (s) (y : s ∈ B) : A ∈ 𝓝[I] s := by
    obtain ⟨i,z,t⟩ := mem_iUnion₂.mp (v y)
    have w : J i ∈ 𝓝[I] s := eventually_nhdsWithin_iff.mpr (mem_interior_iff_mem_nhds.mp t)
    exact mem_of_superset w (subset_iUnion (fun j : r => J j.val) ⟨i,z⟩)
  obtain ⟨s,y⟩ := n
  have sa := mem_of_mem_nhdsWithin (h y).1 (thick s y)
  obtain ⟨i,z⟩ := mem_iUnion.mp sa
  obtain ⟨t,b0,e⟩ := Tip.separates q (lt i.val) (sub _)
  have hit : u ∈ Tip.shadow f A := ⟨s,sa,(h y).2⟩
  refine ⟨A,isCompact_iUnion fun _ => isCompact_Icc,iUnion_subset (fun i => sub i.val),
    ?_,thick,⟨⟨u,hit⟩,?_⟩,⟨(f t).2,⟨t,mem_iUnion.mpr ⟨i,b0⟩,rfl⟩,e⟩⟩
  · intro x m
    obtain ⟨j,y⟩ := mem_iUnion.mp m
    exact g j.val x y
  unfold Tip.shadow A
  rw [image_iUnion]
  refine isPreconnected_iUnion ⟨u,mem_iInter.mpr ?_⟩ ?_
  · intro j
    exact ⟨j.val.val,mem_of_mem_nhdsWithin (h j.val.property).1 (m j.val),(h j.val.property).2⟩
  intro j
  exact isPreconnected_Icc.image _ (c.snd.mono (sub j.val))

variable {ι : Type} {A : ι → Set ℝ}

theorem trace_field [Finite ι] (c : ContinuousOn f I)
    (k : ∀ i, IsCompact (A i)) (s : ∀ i, A i ⊆ I)
    (v : ∀ i, IsConnected (Tip.shadow f (A i)))
    (other : ∀ i, ∃ x ∈ Tip.shadow f (A i), x ≠ u) :
    ∃ ρ > 0, Field (ball u ρ) (fun i => Tip.shadow f (A i)) := by
  choose x m n using other
  have e : ∀ᶠ w in 𝓝 u, ∀ i, w ≠ x i := eventually_all.mpr fun i =>
    isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm (n i))
  obtain ⟨ρ,p,z⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨ρ,p,isOpen_ball,fun i => (k i).image_of_continuousOn (c.snd.mono (s i)),
    ball u ρ,Subset.rfl,isBounded_ball,?_⟩
  intro i
  exact IsConnected.union ⟨x i,m i,fun y => z y i rfl⟩ (v i) (square_exterior u p)

theorem seeded_disk [Finite ι] {B : ι → Set ℝ} {h : Profile ι} {V : ι → Set ℝ}
    (l : a < b) (c : ContinuousOn f (Icc a b)) (q : Thin f (Icc a b) u)
    (k : ∀ i, IsCompact (B i)) (n : ∀ i, (B i).Nonempty)
    (s : ∀ i, B i ⊆ visits f (Icc a b) u) (cover : visits f (Icc a b) u ⊆ ⋃ i, B i)
    (g : ∀ i, ∀ s ∈ B i, ∀ᶠ t in 𝓝[Icc a b] s, h.gate i (f t).1 = 1)
    (o : ∀ i, IsOpen (V i)) (b0 : ∀ i, B i ⊆ V i) (t : T ∈ 𝓝 u) :
    ∃ ρ > 0, ball u ρ ⊆ T ∧ ∃ A : ι → Set ℝ,
      (∀ i, A i ⊆ Icc a b ∩ V i) ∧ (∀ i, ∃ x ∈ visits f (Icc a b) u, A i ∈ 𝓝[Icc a b] x) ∧
      Field (ball u ρ) (fun i => Tip.shadow f (A i)) ∧
      ∀ s ∈ Icc a b, (f s).2 ∈ ball u ρ →
        ∃ i, s ∈ A i ∧ ∀ᶠ t in 𝓝[Icc a b] s, h.gate i (f t).1 = 1 := by
  choose A y using fun i => enlarge l c q (k i) (n i) (s i)
    (p := fun t => t ∈ V i ∧ h.gate i (f t).1 = 1)
    (fun r m => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((o i).mem_nhds (b0 i m)),g i r m] with x a b using ⟨a,b⟩)
  obtain ⟨r,p,z⟩ := trace_field c (fun i => (y i).compact) (fun i => (y i).sub)
    (fun i => (y i).conn) (fun i => (y i).other)
  let P (x) := ∃ i, x ∈ A i ∧ ∀ᶠ t in 𝓝[Icc a b] x, h.gate i (f t).1 = 1
  have near : ∀ x ∈ Icc a b, (f x).2 = u → ∀ᶠ w in 𝓝[Icc a b] x, P w := by
    intro x m f0
    obtain ⟨i,w⟩ := mem_iUnion.mp (cover ⟨m,f0⟩)
    have r := (y i).thick _ w
    filter_upwards [r,eventually_eventually_nhdsWithin.mpr (g i x w)] with v t e using ⟨i,t,e⟩
  obtain ⟨d,pd,a0⟩ := Tip.localize isCompact_Icc c.snd near
  obtain ⟨ρ,pρ,v⟩ := Metric.mem_nhds_iff.mp
    (inter_mem t (inter_mem (ball_mem_nhds _ p) (ball_mem_nhds _ pd)))
  refine ⟨ρ,pρ,fun _ m => (v m).1,A,fun i _ m => ⟨(y i).sub m,((y i).keep _ m).1⟩,?_,
    z.restrict (fun _ m => (v m).2.1) isOpen_ball,fun _ m a => a0 _ m (v a).2.2⟩
  intro i
  obtain ⟨x,r⟩ := n i
  exact ⟨x,s i r,(y i).thick _ r⟩

end
end Tame.Clear
end

/-! ## Intrexagon.ConeCover -/
section

/-!
# Uniform cone data on small products of pieces of a fiber
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def UniformAt (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) (u : Z) :=
  ∀ s ∈ visits f I u, ∀ t ∈ visits f I u,
    (∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (s,t), ¬ R w.1 w.2) ∨
    ∃ J m, 0 ≤ m ∧ ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (s,t),
      R w.1 w.2 ∧ Missing f J m w.1 w.2

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {O T : Set Z}
  {s t δ : ℝ} {u : Z} {x : Strip}
variable {A B A' B' : Set ℝ}

theorem Regime.mono (a : Regime f R A B) (s : A' ⊆ A) (t : B' ⊆ B)
    {g : ℝ → Strip} (l : EqOn g f A') (r : EqOn g f B') :
    Regime g R A' B' := by
  rcases a with h|⟨J,m,p,k⟩
  · exact Or.inl (fun _ x _ y => h _ (s x) _ (t y))
  refine Or.inr ⟨J,m,p,fun i x j y => ?_⟩
  unfold Missing
  rw [l x,r y]
  exact k _ (s x) _ (t y)

theorem UniformAt.cover (a : UniformAt f I R u) (k : IsCompact I) (c : ContinuousOn f I) :
    ∃ δ > 0, ∀ s ∈ visits f I u, ∀ t ∈ visits f I u,
      Regime f R (I ∩ ball s δ) (I ∩ ball t δ) := by
  let H := visits f I u
  let W : Set (Set (ℝ × ℝ)) := {V | IsOpen V ∧
    ((∀ w ∈ V ∩ I ×ˢ I, ¬ R w.1 w.2) ∨
    ∃ J m, 0 ≤ m ∧ ∀ w ∈ V ∩ I ×ˢ I, R w.1 w.2 ∧ Missing f J m w.1 w.2)}
  have cov : H ×ˢ H ⊆ ⋃₀ W := by
    rintro ⟨s,t⟩ ⟨x,y⟩
    rcases a s x t y with h|⟨J,m,p,h⟩
    · obtain ⟨V,z,o,e⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
      exact ⟨V,⟨o,Or.inl fun _ w => z w.1 w.2⟩,e⟩
    obtain ⟨V,z,o,e⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    exact ⟨V,⟨o,Or.inr ⟨J,m,p,fun _ w => z w.1 w.2⟩⟩,e⟩
  have cp := visits_compact k c u
  obtain ⟨δ,p,q⟩ := lebesgue_number_lemma_of_metric_sUnion (c := W) (cp.prod cp)
    (fun _ z => z.1) cov
  refine ⟨δ,p,?_⟩
  intro s x t y
  obtain ⟨V,⟨_,b⟩,z⟩ := q (s,t) ⟨x,y⟩
  have mem (i) (a : i ∈ I ∩ ball s δ) (j) (b : j ∈ I ∩ ball t δ) :
      (i,j) ∈ V ∩ I ×ˢ I := by
    refine ⟨z ?_,a.1,b.1⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨a.2,b.2⟩
  rcases b with b|⟨J,m,r,h⟩
  · exact Or.inl (fun _ i _ j => b _ (mem _ i _ j))
  exact Or.inr ⟨J,m,r,fun _ i _ j => h _ (mem _ i _ j)⟩

/-- Use the cone data of the original curve on the visits that survive.
Choose each band inside the neighborhood where the two curves agree. -/
theorem UniformAt.seeded (a : UniformAt f (Icc s t) R u) (l : s < t)
    (cf : ContinuousOn f (Icc s t)) {g : ℝ → Strip} (c : ContinuousOn g (Icc s t))
    (j : InjOn g (Icc s t)) (q : Thin g (Icc s t) u) (closed : IsClosed F)
    (fr : Free g (Icc s t) F u) (sub : visits g (Icc s t) u ⊆ visits f (Icc s t) u)
    (same : ∀ x ∈ visits g (Icc s t) u, g =ᶠ[𝓝[Icc s t] x] f)
    (H : Set ℝ → Prop) (local0 : ∀ x ∈ visits f (Icc s t) u,
      ∃ V ∈ 𝓝[Icc s t] x, ∀ A ⊆ V, H A) :
    ∃ ι : Type, Finite ι ∧ ∃ (A : ι → Set ℝ) (h : Profile ι) (ρ : ℝ), 0 < ρ ∧
      Stage g (Icc s t) R F (ball u ρ) A h ∧ (∀ i, H (A i)) ∧
      (∀ i, EqOn g f (A i)) ∧ ∀ i, ∃ x ∈ visits f (Icc s t) u, A i ∈ 𝓝[Icc s t] x := by
  obtain ⟨δ,p,z⟩ := a.cover isCompact_Icc cf
  let I := Icc s t
  let X := visits g I u
  have k := visits_compact isCompact_Icc c u
  have room (x : X) : ∃ O, IsOpen O ∧ x.val ∈ O ∧
      ∀ A ⊆ I ∩ O, H A ∧ EqOn g f A := by
    obtain ⟨V,v,h⟩ := local0 x (sub x.property)
    obtain ⟨O,e,o,m⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((eventually_mem_set.mpr v).and (same x x.property)))
    exact ⟨O,o,m,fun A w => ⟨h _ (fun _ t => (e (w t).2 (w t).1).1),
      fun _ t => (e (w t).2 (w t).1).2⟩⟩
  choose O o m ok using room
  let V (x : X) := ball x.val δ ∩ O x
  have vo (x) : IsOpen (V x) := isOpen_ball.inter (o x)
  obtain ⟨ι,fin,B,v,h,d,b⟩ := pieces (U := V) k (visits_sparse q)
    vo (fun x m0 => ⟨⟨x,m0⟩,mem_ball_self p,m _⟩)
  have member (i) := sub (v i).property
  have sub (i) := (h i).2.2.1
  have cp (i) := (h i).1
  obtain ⟨y,T,w,safe,e⟩ := free_profile c j closed fr cp sub d
  obtain ⟨ρ,o,m,A,u0,n,r,t0⟩ := seeded_disk (V := fun i => V (v i)) l c q
    cp (fun i => (h i).2.1) sub b e (fun i => vo (v i)) (fun i => (h i).2.2.2) w
  have near (i) : A i ⊆ Icc s t ∩ ball (v i).val δ :=
    fun _ m => ⟨(u0 i m).1,(u0 i m).2.1⟩
  have good (i) := ok (v i) (A i) (fun _ a => ⟨(u0 i a).1,(u0 i a).2.2⟩)
  have eq (i) := (good i).2
  refine ⟨ι,fin,A,y,ρ,o,⟨r,?_,fun i => (u0 i).trans inter_subset_left,t0,
    fun _ z a => safe _ z (m a)⟩,fun i => (good i).1,eq,?_⟩
  · exact fun i j => (z _ (member i) _ (member j)).mono (near i) (near j) (eq i) (eq j)
  intro i
  obtain ⟨x,m,w⟩ := n i
  exact ⟨x,⟨m.1,by rw [← eq i (mem_of_mem_nhdsWithin m.1 w)]; exact m.2⟩, w⟩

end
end Tame.Clear
end

/-! ## Intrexagon.DirectRules -/
section

/-!
# A sweep on the bands of the cone cover
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {R : ℝ → ℝ → Prop} {F : Set Strip} {D K : Set Z} {s t : ℝ} {u : Z}
  {x : Strip} {M : Strip ≃ₜ Strip}
theorem UniformAt.sweep (a : UniformAt f (Icc s t) R u) (l : s < t)
    (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (q : Thin f (Icc s t) u) (cf : IsClosed F) (fr : Free f (Icc s t) F u)
    (e : Graph.Thin (bad f (Icc s t) R)) :
    ∃ ρ > 0, ∀ K D, IsCompact K → K ⊆ D → IsOpen D → D ⊆ ball u ρ →
      ∃ M, Sweep f (Icc s t) R F D K M := by
  obtain ⟨ι,b,A,h,r,p,stage,_⟩ := a.seeded l c c j q cf fr Subset.rfl
    (fun _ _ => .rfl) (fun _ => True) (fun _ _ => ⟨univ,univ_mem,fun _ _ => trivial⟩)
  exact ⟨r,p,fun _ _ k s o d => stage.sweep e k s o d⟩

end
end Tame.Clear
end

/-! ## Intrexagon.LayerCover -/
section

/-!
# Clopen layers subordinate to local planar instructions
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def SmallSet (D : Set Z) (ε : ℝ) := ∀ x ∈ D, ∀ y ∈ D, dist x y < ε

variable {X U V D K : Set Z} {x : Z} {δ : ℝ} {P : Set Z → Prop}

theorem SmallSet.mono (h : SmallSet D δ) (s : K ⊆ D) : SmallSet K δ :=
  fun x a y b => h x (s a) y (s b)

theorem small_ball (x : Z) (_p : 0 < δ) : SmallSet (ball x (δ/2)) δ := by
  intro y a z b
  have k := (dist_triangle y x z).trans_lt
    (add_lt_add (mem_ball.mp a) ((dist_comm x z).trans_lt (mem_ball.mp b)))
  rwa [add_halves] at k

theorem clopen_part (c : IsCompact X) (q : IsTotallyDisconnected X)
    (a : IsOpen V) (m : x ∈ X) (z : x ∈ V) :
    ∃ B : Set X, IsClopen B ∧ (⟨x,m⟩ : X) ∈ B ∧ B ⊆ Subtype.val ⁻¹' V := by
  let := isCompact_iff_compactSpace.mp c
  let _ := totallyDisconnectedSpace_subtype_iff.mpr q
  exact exists_isClopen_mem_of_isOpen (a.preimage continuous_subtype_val) z

def Offers (X U : Set Z) (P : Set Z → Prop) :=
  ∀ x ∈ X ∩ U, ∃ V ∈ 𝓝 x, ∀ D, IsOpen D → D ⊆ V → P D

theorem Offers.choose (a : Offers X U P) (o : IsOpen U) (m : x ∈ X ∩ U) (p : 0 < δ) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SmallSet V δ ∧ ∀ D, IsOpen D → D ⊆ V → P D := by
  obtain ⟨W,h,w⟩ := a _ m
  obtain ⟨V,d,v,u⟩ := _root_.mem_nhds_iff.mp
    (inter_mem h (inter_mem (o.mem_nhds m.2) (ball_mem_nhds x (half_pos p))))
  exact ⟨V,v,u,fun _ y => (d y).2.1,(small_ball x p).mono (fun _ y => (d y).2.2),
    fun D z s => w D z (fun _ y => (d (s y)).1)⟩

end
end Tame.Clear
end

/-! ## Intrexagon.LayerFamily -/
section

/-!
# A null family of disjoint open patches with compact objectives
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Family {ι : Type} (X U : Set Z) (P : Set Z → Prop) (δ : ℝ)
    (K D : ι → Set Z) : Prop where
  comp : ∀ i, IsCompact (K i)
  inside : ∀ i, K i ⊆ D i
  op : ∀ i, IsOpen (D i)
  loc : ∀ i, D i ⊆ U
  dis : Pairwise fun i j => Disjoint (D i) (D j)
  cover : X ∩ U ⊆ ⋃ i, K i
  hold : ∀ i, P (D i)
  small : ∀ i, SmallSet (D i) δ
  tail : ∀ ε > 0, ∀ᶠ i in cofinite, SmallSet (D i) ε

variable {X U : Set Z} {δ : ℝ} {P : Set Z → Prop}

theorem index_small {ι : ℕ → Type} [∀ n, Finite (ι n)] :
    Tendsto (fun i : Σ n, ι n => i.1) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  intro S h
  change {i : Σ n, ι n | i.1 ∈ S}ᶜ.Finite
  have b : Sᶜ.Finite := h
  exact (b.sigma (t := fun _ => univ) (fun _ _ => finite_univ)).subset fun _ x => ⟨x,trivial⟩

theorem nested_parts {ι : Type} [Countable ι] {V : ι → Set Z} {W : ι → Set X}
    (c : IsCompact X) (v : ∀ i, IsOpen (V i)) (w : ∀ i, IsClopen (W i))
    (s : ∀ i, W i ⊆ Subtype.val ⁻¹' V i)
    (d : Pairwise fun i j => Disjoint (W i) (W j)) :
    ∃ D : ι → Set Z,
      (∀ i, IsOpen (D i) ∧ Subtype.val '' W i ⊆ D i ∧ D i ⊆ V i) ∧
      Pairwise fun i j => Disjoint (D i) (D j) := by
  let := isCompact_iff_compactSpace.mp c
  choose A o y using fun i => isOpen_induced_iff.mp (w i).isOpen
  let L (i) := V i ∩ A i
  let K (i) := Subtype.val '' W i
  have a (i) : IsClosed (K i) :=
    ((w i).isClosed.isCompact.image continuous_subtype_val).isClosed
  have b (i) : K i ⊆ L i := by
    rintro _ ⟨x,m,rfl⟩
    exact ⟨s i m,show x ∈ Subtype.val ⁻¹' A i by rwa [y]⟩
  have e (i j) (n : i ≠ j) : Disjoint (K i) (L j) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,m,rfl⟩ k
    exact disjoint_left.mp (d n) m (by rw [← y]; exact k.2)
  obtain ⟨D,z,p⟩ := open_parts a (fun i => (v i).inter (o i)) b e
  exact ⟨D,fun i => ⟨(z i).1,(z i).2.1,fun _ k => ((z i).2.2 (subset_closure k)).1⟩,p⟩

theorem Offers.family (a : Offers X U P) (c : IsCompact X) (q : IsTotallyDisconnected X)
    (o : IsOpen U) (p : 0 < δ) : ∃ ι : Type, Countable ι ∧
      ∃ K D : ι → Set Z, Family X U P δ K D := by
  classical
  let := isCompact_iff_compactSpace.mp c
  let Y := (Subtype.val ⁻¹' U : Set X)
  have y : IsOpen Y := o.preimage continuous_subtype_val
  let _ := y.isLocallyClosed.locallyCompactSpace
  obtain ⟨K,k,e⟩ : IsSigmaCompact Y := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  choose V v m s r useD using fun n (x : Y) =>
    a.choose o (x := x.val.val) ⟨x.val.property,x.property⟩ (lt_min p (Tame.Placed.scale_pos n))
  choose B b h l using fun n (x : Y) => clopen_part c q (v n x) x.val.property (m n x)
  have cover (n) : K n ⊆ ⋃ x, B n x := by
    intro x z
    have u : x ∈ Y := e ▸ mem_iUnion.mpr ⟨n,z⟩
    exact mem_iUnion.mpr ⟨⟨x,u⟩,h _ _⟩
  choose I finite_cover using fun n => (k n).elim_finite_subcover (B n) (fun x => (b n x).isOpen) (cover n)
  let J := Σ n, ↥(I n)
  let L (i : J) := B i.1 i.2.val
  let A (i : J) := V i.1 i.2.val
  obtain ⟨W,w,d,b⟩ := Continuation.disjoint_refinement L (fun i => b _ _)
  have sub (i) : W i ⊆ Subtype.val ⁻¹' A i := (w i).2.trans (l _ _)
  obtain ⟨D,t,z⟩ := nested_parts c (fun i => v _ _) (fun i => (w i).1) sub d
  refine ⟨J,inferInstance,fun i => Subtype.val '' W i,D,
    fun i => (w i).1.isClosed.isCompact.image continuous_subtype_val,
    fun i => (t i).2.1,fun i => (t i).1,
    fun i => (t i).2.2.trans (s _ _),z,?_,
    fun i => useD i.1 i.2.val _ (t i).1 (t i).2.2,?_,?_⟩
  · rintro x ⟨m,y⟩
    have u : (⟨x,m⟩ : X) ∈ Y := y
    rw [← e] at u
    obtain ⟨n,v⟩ := mem_iUnion.mp u
    obtain ⟨i,a,t⟩ := mem_iUnion₂.mp (finite_cover n v)
    obtain ⟨j,l⟩ := mem_iUnion.mp (b (mem_iUnion.mpr ⟨⟨n,⟨i,a⟩⟩,t⟩))
    exact mem_iUnion.mpr ⟨j,⟨_,l,rfl⟩⟩
  · intro i x m y n
    exact (r i.1 i.2.val _ ((t i).2.2 m) _ ((t i).2.2 n)).trans_le (min_le_left _ _)
  intro ε pe
  have low : ∀ᶠ i : J in cofinite, Tame.Placed.scale i.1 < ε :=
    (Tame.Placed.scale_small.comp (index_small (ι := fun n => ↥(I n)))).eventually (gt_mem_nhds pe)
  filter_upwards [low] with i v
  intro x m y n
  exact (r i.1 i.2.val _ ((t i).2.2 m) _ ((t i).2.2 n)).trans
    ((min_le_right _ _).trans_lt v)

end
end Tame.Clear
end

/-! ## Intrexagon.CountableRooms -/
section

/-!
# Assembling a countable null family without choosing an enumeration
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {ι : Type} {S : ι → Set Strip} {M : ι → Strip ≃ₜ Strip}

theorem countable_place [Countable ι] (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (off : ∀ i x, x ∉ S i → M i x = x) (ap : ∀ i, PL.Made (M i))
    (tail : ∀ ε > 0, ∀ᶠ i in cofinite, Stack.Small (M i) ε) :
    ∃ G : Strip ≃ₜ Strip, PL.Made G ∧
      (∀ i, ∀ x ∈ S i, G x = M i x) ∧
      (∀ x, (∀ i, x ∉ S i) → G x = x) := by
  obtain ⟨e,h⟩ := Countable.exists_injective_nat ι
  let A := Function.extend e S (fun _ => ∅)
  let H := Function.extend e M (fun _ => Homeomorph.refl Strip)
  have y (i) : A (e i) = S i := h.extend_apply _ _ _
  have z (i) : H (e i) = M i := h.extend_apply _ _ _
  have a {n} (m : n ∉ range e) : A n = ∅ := Function.extend_apply' _ _ n m
  have b {n} (m : n ∉ range e) : H n = Homeomorph.refl Strip := Function.extend_apply' _ _ n m
  have sep : Separate A H := by
    constructor
    · intro n m ne
      change Disjoint (A n) (A m)
      by_cases p : n ∈ range e
      · by_cases q : m ∈ range e
        · obtain ⟨i,rfl⟩ := p
          obtain ⟨j,rfl⟩ := q
          rw [y,y]
          exact dis (fun w => ne (congrArg _ w))
        rw [a q]
        exact disjoint_empty _
      rw [a p]
      exact empty_disjoint _
    · intro n x m
      by_cases r : n ∈ range e
      · obtain ⟨i,rfl⟩ := r
        rw [z]
        exact off i x (by rwa [y] at m)
      rw [b r]; rfl
    intro ε p
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [((eventually_cofinite.mp (tail ε p)).image e).eventually_cofinite_notMem]
      with n m
    by_cases r : n ∈ range e
    · obtain ⟨i,rfl⟩ := r
      rw [z]
      exact not_not.mp fun v => m ⟨i,v,rfl⟩
    rw [b r]
    exact fun _ => (dist_self _).trans_lt p
  have ah (n) : PL.Made (H n) := by
    by_cases r : n ∈ range e
    · obtain ⟨i,rfl⟩ := r
      rw [z]; exact ap i
    rw [b r]
    exact (PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made
  obtain ⟨G,g,on,fix⟩ := sep.assemble ah
  refine ⟨G,g,fun i x m => ?_,fun x m => fix x ?_⟩
  · rw [on (e i) x (by rwa [y]),z]
  intro n
  by_cases r : n ∈ range e
  · obtain ⟨i,rfl⟩ := r
    rw [y]; exact m i
  rw [a r]; exact notMem_empty _

end
end Tame.Clear
end

/-! ## Intrexagon.PatchUnion -/
section

/-!
# Gluing all horizontal sweeps over a projected error set
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Sweeps (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) (F : Set Strip) (D : Set Z) :=
  ∀ K, IsCompact K → K ⊆ D → ∃ M, Sweep f I R F D K M

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D K : Set Z}
  {s t δ : ℝ} {x : Strip} {M : Strip ≃ₜ Strip}
variable {ι : Type} {X U : Set Z} {P : Set Z → Prop}
  {B W : ι → Set Z} {G : ι → Strip ≃ₜ Strip}

/-- Place any countable selection of disjoint sweeps that shrink to zero.
Only coverage of the requested target is needed. -/
theorem place_sweeps [Countable ι] (op : ∀ i, IsOpen (W i))
    (apart : Pairwise fun i j => Disjoint (W i) (W j))
    (tail : ∀ ε > 0, ∀ᶠ i in cofinite, SmallSet (W i) ε)
    (inside : ∀ i, B i ⊆ W i) (cover : K ⊆ ⋃ i, B i)
    (p : ∀ i, Sweep f I R F (W i) (B i) (G i)) (c : ContinuousOn f I) :
    ∃ M, Sweep f I R F (⋃ i, W i) K M ∧
      (∀ i x, x.2 ∈ W i → M x = G i x) := by
  let S (i) := (Prod.snd ⁻¹' W i : Set Strip)
  have dis : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ n => Disjoint.preimage _ (apart n)
  obtain ⟨M,m,y,z⟩ := countable_place dis (fun i x n => (p i).outside x n)
    (fun i => (p i).approx)
    (fun ε h => (tail ε h).mono fun i v => short_in_patch (p i).height (p i).outside h v)
  have off (x : Strip) (n : x.2 ∉ ⋃ i, W i) : M x = x :=
    z x fun i k => n (mem_iUnion.mpr ⟨i,k⟩)
  have on (i) (x : Strip) (h : x.2 ∈ W i) : M x = G i x := y _ x h
  have same (i) (x : Strip) : (M x).2 ∈ W i ↔ x.2 ∈ W i := by
    have stays (y : Strip) : (G i y).2 ∈ W i ↔ y.2 ∈ W i := stays_in_patch (p i).outside
    constructor
    · intro m
      have v := (stays ((G i).symm (M x))).mp (by rwa [Homeomorph.apply_symm_apply])
      have e := M.injective ((on i _ v).trans ((G i).apply_symm_apply _))
      exact e ▸ v
    intro h
    rw [on i x h]
    exact (stays x).mpr h
  refine ⟨M,⟨m,?_,?_,off,?_,?_⟩,on⟩
  · intro x
    by_cases n : x.2 ∈ ⋃ i, W i
    · obtain ⟨i,w⟩ := mem_iUnion.mp n
      rw [on i x w,(p i).height]
    rw [off x n]
  · intro x g
    by_cases n : x.2 ∈ ⋃ i, W i
    · obtain ⟨i,w⟩ := mem_iUnion.mp n
      exact (on i x w).trans ((p i).fixed g)
    exact off x n
  · intro s b v
    obtain ⟨i,h⟩ := mem_iUnion.mp v
    obtain ⟨L,l⟩ := (p i).chart _ b h
    refine ⟨L,?_⟩
    filter_upwards [l,(c.snd s b).preimage_mem_nhdsWithin ((op i).mem_nhds h)] with t k r
    rw [on i (f t) r,k]
  · intro s b t v r e
    have both (i) : (f s).2 ∈ W i ↔ (f t).2 ∈ W i := by rw [← same i,e,same]
    have zero : M (f s) = f s ∧ M (f t) = f t := by
      by_cases n : (f s).2 ∈ ⋃ i, W i
      · obtain ⟨i,w⟩ := mem_iUnion.mp n
        rw [on i _ w,on i _ ((both i).mp w)] at e ⊢
        have h := (p i).remaining _ b _ v r e
        exact ⟨h.1,h.2.1⟩
      refine ⟨off _ n,off _ ?_⟩
      intro w
      obtain ⟨i,h⟩ := mem_iUnion.mp w
      exact n (mem_iUnion.mpr ⟨i,(both i).mpr h⟩)
    refine ⟨zero.1,zero.2,?_⟩
    intro k
    obtain ⟨i,h⟩ := mem_iUnion.mp (cover k)
    have w := inside i h
    rw [on i _ w,on i _ ((both i).mp w)] at e
    exact ((p i).remaining _ b _ v r e).2.2 h

theorem Family.glue [Countable ι] (a : Family X U P δ B W)
    (p : ∀ i, Sweep f I R F (W i) (B i) (G i)) (c : ContinuousOn f I) (d : 0 < δ) :
    ∃ M, Sweep f I R F (⋃ i, W i) (X ∩ U) M ∧ Stack.Small M δ := by
  obtain ⟨M,h,on⟩ := place_sweeps a.op a.dis a.tail a.inside a.cover p c
  refine ⟨M,h,?_⟩
  intro x
  by_cases n : x.2 ∈ ⋃ i, W i
  · obtain ⟨i,w⟩ := mem_iUnion.mp n
    rw [on i x w]
    exact short_in_patch (p i).height (p i).outside d (a.small i) x
  rw [h.outside x n,dist_self]
  exact d

theorem Offers.global (a : Offers X U (Sweeps f I R F))
    (k : IsCompact X) (q : IsTotallyDisconnected X)
    (o : IsOpen U) (c : ContinuousOn f I) (d : 0 < δ) :
    ∃ D ⊆ U, ∃ M, Sweep f I R F D (X ∩ U) M ∧ Stack.Small M δ := by
  obtain ⟨ι,b,K,D,v⟩ := a.family k q o d
  choose G g using fun i => v.hold i _ (v.comp i) (v.inside i)
  exact ⟨_,iUnion_subset v.loc,v.glue g c d⟩

theorem global_sweep (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (q : ∀ v, Thin f (Icc s t) v) (cf : IsClosed F)
    (e : Graph.Thin (bad f (Icc s t) R)) (k : IsCompact X) (h : IsTotallyDisconnected X)
    (o : IsOpen U) (a : ∀ v ∈ X ∩ U, UniformAt f (Icc s t) R v ∧ Free f (Icc s t) F v)
    (d : 0 < δ) :
    ∃ D ⊆ U, ∃ M, Sweep f (Icc s t) R F D (X ∩ U) M ∧ Stack.Small M δ := by
  apply Offers.global _ k h o c d
  intro x m
  obtain ⟨p,r⟩ := a x m
  obtain ⟨ρ,b,w⟩ := p.sweep l c j (q x) cf r e
  exact ⟨ball x ρ,ball_mem_nhds _ b,fun D op z K v i => w K D v i op z⟩

end
end Tame.Clear
end

/-! ## Intrexagon.FiniteHoles -/
section

/-!
# Closedness away from the exceptional fibers
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D : Set Z} {s t δ : ℝ}
  {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {X : Set Z}

theorem compact_bad (k : IsCompact I) (c : ContinuousOn f I) (R : ℝ → ℝ → Prop) :
    IsCompact (closure (bad f I R)) := by
  have h : IsCompact (Tip.shadow f I) := k.image_of_continuousOn c.snd
  apply h.of_isClosed_subset isClosed_closure
  exact closure_minimal (by rintro x ⟨s,m,t,n,r,e,l⟩; exact ⟨s,m,e⟩) h.isClosed

theorem UniformAt.closed (a : UniformAt f I R u) (k : IsCompact I) (c : ContinuousOn f I)
    (m : u ∈ closure (bad f I R)) : u ∈ bad f I R := by
  let A := {w ∈ I ×ˢ I | R w.1 w.2}
  let Y := Prod.map (fun s => (f s).2) (fun t => (f t).2)
  have sub : closure A ⊆ I ×ˢ I := closure_minimal (fun _ b => b.1) (k.prod k).isClosed
  have z := ((k.prod k).of_isClosed_subset isClosed_closure sub).image_of_continuousOn
    ((c.snd.prodMap c.snd).mono sub)
  have d : MapsTo Function.diag (bad f I R) (Y '' closure A) := by
    rintro x ⟨s,h,t,g,r,e,b⟩
    exact ⟨(s,t),subset_closure ⟨⟨h,g⟩,r⟩,Prod.ext e b⟩
  have y := d.closure continuous_diag m
  rw [show closure (Y '' closure A) = _ from z.isClosed.closure_eq] at y
  obtain ⟨⟨s,t⟩,l,w⟩ := y
  have es : (f s).2 = u := congrArg Prod.fst w
  have et : (f t).2 = u := congrArg Prod.snd w
  have i := sub l
  refine ⟨s,i.1,t,i.2,?_,es,et⟩
  rcases a s ⟨i.1,es⟩ t ⟨i.2,et⟩ with v|⟨_,_,_,v⟩
  · obtain ⟨x,q,r⟩ := mem_closure_iff_nhds.mp l _ (eventually_nhdsWithin_iff.mp v)
    exact (q r.1 r.2).elim
  exact (v.self_of_nhdsWithin i).1

theorem thin_closure (k : IsCompact I) (c : ContinuousOn f I) (q : Graph.Thin (bad f I R))
    (fin : X.Finite) (h : ∀ u ∉ X, UniformAt f I R u) :
    IsTotallyDisconnected (closure (bad f I R)) := by
  have sub : closure (bad f I R) ⊆ X ∪ bad f I R := by
    intro u m
    by_cases z : u ∈ X
    · exact Or.inl z
    exact Or.inr ((h u z).closed k c m)
  intro D d e
  by_cases z : D ⊆ X
  · exact fin.countable.isTotallyDisconnected D z e
  obtain ⟨u,m,v⟩ := not_subset.mp z
  exact q.isolated fin.isClosed e (d.trans sub) m v

theorem away (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (q : ∀ v, Thin f (Icc s t) v) (cf : IsClosed F) (e : Graph.Thin (bad f (Icc s t) R))
    (fin : X.Finite) (a : ∀ v ∉ X, UniformAt f (Icc s t) R v)
    (z : ∀ v ∈ bad f (Icc s t) R, v ∉ X → Free f (Icc s t) F v)
    (d : 0 < δ) :
    ∃ D ⊆ Xᶜ, ∃ M, Sweep f (Icc s t) R F D (closure (bad f (Icc s t) R) ∩ Xᶜ) M ∧
      Stack.Small M δ :=
  global_sweep l c j q cf e (compact_bad isCompact_Icc c R)
    (thin_closure isCompact_Icc c e fin a) fin.isClosed.isOpen_compl
    (fun v m => ⟨a v m.2,z v ((a v m.2).closed isCompact_Icc c m.1) m.2⟩) d

end
end Tame.Clear
end

/-! ## Intrexagon.WeakRanks -/
section

/-!
# The two open ranks satisfy the cone cover off their cut projections
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

def frame (a b : ℝ) (n : b ≠ 0) : Z ≃ₜ Z where
  toFun := Graph.shear a b
  invFun := Graph.unshear a b
  left_inv := Graph.undo a n
  right_inv := by
    intro z
    ext <;> simp [Graph.shear,Graph.unshear] <;> field_simp
    ring
  continuous_toFun := Graph.cont_shear _ _
  continuous_invFun := by unfold Graph.unshear; fun_prop

def adverse (f : ℝ → Strip) (P Q : Set ℝ) (s t : ℝ) :=
  s ∈ Q ∧ t ∈ P ∧ (f s).1 < (f t).1

def StableRank (f : ℝ → Strip) (I P : Set ℝ) (u : Z) :=
  ∀ s ∈ visits f I u, ∀ᶠ t in 𝓝[I] s, t ∈ P ↔ s ∈ P

variable {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip} {X : Set Z} {u : Z}
  {s t i j b e δ : ℝ} {M : Strip ≃ₜ Strip}

theorem adverse_bad (a : Pieces f I P Q) : bad f I (adverse f P Q) = ErrorFootprint f P Q := by
  ext x
  constructor
  · rintro ⟨s,_,t,_,⟨y,z,l⟩,p,q⟩
    exact ⟨t,⟨z,s,y,l,q.trans p.symm⟩,q⟩
  rintro ⟨t,⟨z,s,y,l,g⟩,q⟩
  exact ⟨s,a.last y,t,a.first z,⟨y,z,l⟩,g.symm.trans q,q⟩

def Framed (f : ℝ → Strip) (I : Set ℝ) (i j : ℝ) :=
  ∃ (J : Z ≃ₜ Z) (m : ℝ), 0 ≤ m ∧ ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (j,i),
    Missing f J m w.1 w.2

structure FramedErrors (f : ℝ → Strip) (I P Q : Set ℝ) : Prop where
  small : Graph.Thin (ErrorFootprint f P Q)
  cones : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → Framed f I i j
  off : ∀ z ∈ ErrorFootprint f P Q, z.2 ≠ 0

theorem _root_.Tame.Level.PairCone.framed (h : PairCone f I i j) : Framed f I i j := by
  obtain ⟨a,b,n,hb,k⟩ := h
  exact ⟨frame a b hb,n,Nat.cast_nonneg _,k⟩

theorem _root_.Tame.Level.WeakErrors.framed (g : WeakErrors f I P Q) : FramedErrors f I P Q :=
  ⟨g.small,fun _ m _ n l e => (g.cones _ m _ n l e).framed,g.off⟩

theorem local_uniform (a : Pieces f I P Q) (d : Disjoint P Q)
    (z : StableRank f I P u) (v : StableRank f I Q u)
    (k : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → (f j).2 = u → Framed f I i j) :
    UniformAt f I (adverse f P Q) u := by
  intro s m t n
  have q : ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (s,t),
      (w.1 ∈ Q ↔ s ∈ Q) ∧ (w.2 ∈ P ↔ t ∈ P) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk (v s m) (z t n)
  by_cases y : s ∈ Q ∧ t ∈ P
  · have eq := n.2.trans m.2.symm
    have ne : (f t).1 ≠ (f s).1 := by
      intro h
      exact disjoint_left.mp d y.2 ((a.inj n.1 m.1 (Prod.ext h eq)).symm ▸ y.1)
    have ct := (a.cont.fst.prodMap a.cont.fst) (s,t) (show (s,t) ∈ I ×ˢ I from ⟨m.1,n.1⟩)
    rcases ne.lt_or_gt with l|l
    · left
      have hold := ct.snd.eventually_lt ct.fst l
      exact hold.mono fun _ h r => h.not_gt r.2.2
    obtain ⟨J,r,p,g⟩ := k t y.2 s y.1 l eq m.2
    refine Or.inr ⟨J,r,p,?_⟩
    filter_upwards [q,g,ct.fst.eventually_lt ct.snd l] with w e b z using
      ⟨⟨e.1.mpr y.1,e.2.mpr y.2,z⟩,b⟩
  exact Or.inl (q.mono fun _ g r => y ⟨g.1.mp r.1,g.2.mp r.2.1⟩)

theorem weak_uniform (a : Pieces f I P Q) (d : Disjoint P Q)
    (z : StableRank f I P u) (v : StableRank f I Q u)
    (k : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → PairCone f I i j) :
    UniformAt f I (adverse f P Q) u := by
  apply local_uniform a d z v
  exact fun _ x _ y t e _ => (k _ x _ y t e).framed

/-- The exceptional projections can be left fixed when none carries
an error. The same proof applies to one cut or to both cuts. -/
theorem FramedErrors.clear_away (w : FramedErrors f (Icc s t) P Q)
    (l : s < t) (a : Pieces f (Icc s t) P Q) (d : Disjoint P Q)
    (q : ∀ v, Thin f (Icc s t) v) (cf : IsClosed F)
    (x : X.Finite) (dis : Disjoint (ErrorFootprint f P Q) X)
    (stable : ∀ u ∉ X, StableRank f (Icc s t) P u ∧ StableRank f (Icc s t) Q u)
    (fr : ∀ v ∈ ErrorFootprint f P Q, Free f (Icc s t) F v) : OpenMotion f s t P Q F := by
  have sp := w.small
  rw [← adverse_bad a] at fr sp
  intro δ p
  obtain ⟨D,_,M,r,b⟩ := away l a.cont a.inj q cf sp x
    (fun u y => local_uniform a d (stable u y).1 (stable u y).2
      (fun _ i _ j l e _ => w.cones _ i _ j l e)) (fun _ m _ => fr _ m) p
  refine ⟨M,r.approx,b,r.fixed,?_,r.thin q ordConnected_Icc⟩
  intro i m j n e
  by_contra! k
  simp only [Function.comp_apply,r.height] at k
  obtain ⟨y,v,z⟩ := r.remaining _ (a.last n) _ (a.first m) ⟨n,m,k⟩ e.symm
  simp only [Function.comp_apply,y,v] at e
  have err : (f j).2 ∈ ErrorFootprint f P Q := ⟨i,⟨m,j,n,k,e⟩,e⟩
  apply z
  rw [adverse_bad a]
  exact ⟨subset_closure err,disjoint_left.mp dis err⟩

end
end Tame.Clear
end

/-! ## Intrexagon.SingleSweep -/
section

/-!
# The one-cut ordering problem away from the cut fiber
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

variable {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip} {X : Set Z} {u : Z}
  {s t i j b e δ : ℝ} {M : Strip ≃ₜ Strip}

theorem interval_ranks (m : u ≠ (f b).2) :
    StableRank f (Icc s t) (Ico s b) u ∧ StableRank f (Icc s t) (Ioc b t) u := by
  have l : ∀ i ∈ visits f (Icc s t) u, i ≠ b :=
    fun _ y v => m (y.2.symm.trans (by rw [v]))
  constructor
  · intro i y
    rcases (l i y).lt_or_gt with k|k
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)]
        with x a p using iff_of_true ⟨a.1,p⟩ ⟨y.1.1,k⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds k)] with x h
    exact iff_of_false (fun z => h.not_gt z.2) (fun z => k.not_gt z.2)
  intro i y
  rcases (l i y).lt_or_gt with k|k
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)] with x h
    exact iff_of_false (fun z => h.not_gt z.1) (fun z => k.not_gt z.1)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds k)]
    with x a p using iff_of_true ⟨p,a.2⟩ ⟨k,y.1.2⟩

theorem split_ranks (h : SplitAt s b t P Q) (m : u ≠ (f b).2) :
    StableRank f (Icc s t) P u ∧ StableRank f (Icc s t) Q u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact interval_ranks m
  exact (interval_ranks m).symm

theorem split_disjoint (h : SplitAt s b t P Q) : Disjoint P Q := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact disjoint_left.mpr fun _ x y => x.2.not_gt y.1
  exact disjoint_left.mpr fun _ x y => x.1.not_gt y.2

theorem FramedErrors.open_motion (w : FramedErrors f (Icc s t) P Q)
    (h : HalfFrame f s b t e P Q F) (center : f e ∈ F → (f e).2 ∉ ErrorFootprint f P Q)
    (none : (f b).2 ∉ ErrorFootprint f P Q) : OpenMotion f s t P Q F := by
  refine w.clear_away (h.cut.1.trans h.cut.2) h.tk (split_disjoint h.div)
    h.thin h.closed (finite_singleton _) (disjoint_singleton_right.mpr none)
    (fun _ n => split_ranks h.div n) ?_
  intro v y i m u
  obtain rfl := h.locked i m.1 u
  exact center u (m.2.symm ▸ y)

theorem open_of_clear_cut (h : HalfFrame f s b t e P Q F) (w : WeakErrors f (Icc s t) P Q)
    (center : f e ∈ F → (f e).2 ∉ ErrorFootprint f P Q) (none : (f b).2 ∉ ErrorFootprint f P Q) :
    OpenMotion f s t P Q F := by
  exact w.framed.open_motion h center none

end
end Tame.Clear
end

/-! ## Intrexagon.TerminalMoves -/
section

/-!
# Only terminal guards with an actual adverse pair on the cut fiber remain
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

inductive Guided (J : Camera) (K : Knot) (p A b C : ℝ) : Set ℝ → Set ℝ → Prop
  | forward {a} : a ∈ Ico A b → TerminalF J K p .plane (Icc A C) a b →
      Guided J K p A b C (Ico A b) (Ioc b C)
  | backward {d D} : d ∈ Ioc b C → TerminalB J K p .plane D b d →
      Ico A C ⊆ D → (proj J K p C = proj J K p b → ordinate J K p C ≠ 0 → C ∈ D) →
      Guided J K p A b C (Ioc b C) (Ico A b)

variable {A b C e p L t R i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}

theorem OrdinaryData.guided (h : OrdinaryData J K p L t R A b C f P Q F)
    (hit : (f b).2 ∈ ErrorFootprint f P Q) :
    ordinate J K p b ≠ 0 ∧ Guided J K p A b C P Q := by
  have nz : ordinate J K p b ≠ 0 := fun z => h.fiber.1 z hit
  have m := Ioo_subset_Icc_self h.frame.cut
  have e := (h.fiber.2 nz b m rfl).1.here m
  have weak : proj J K p b ∈ Graph.weak J K p (Graph.ordinary J K p) := by
    obtain ⟨i,⟨mi,j,mj,l,q⟩,z⟩ := hit
    have g := h.traces i mi j mj l q
    exact ⟨j,g.aligned.on.trans_ne g.off,i,g.aligned,g.weak,
      (g.low.here (h.frame.tk.last mj)).symm.trans (q.symm.trans (z.trans e))⟩
  refine ⟨nz,?_⟩
  rcases h.source with a|⟨rfl,rfl,ne,d,md,g⟩
  case inr => exact .backward (Ioo_subset_Ioc_self md) g Subset.rfl (fun e => (ne e).elim)
  cases a with
  | forward a r => exact .forward a r
  | backward d r s w => exact .backward d r s (fun _ n => w.resolve_right n)
  | ordinary _ r => exact (r.skips h.dust.sparse weak).elim

end
end Tame.Level
end

/-! ## Intrexagon.RootSides -/
section

/-!
# Selecting a movable band while a central group remains fixed
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

/-- The central group lies on the closed side of U. Every target
band is on the other side and has thin contacts with that boundary. -/
structure Root {ι : Type} (D : Set Z) (u : Z) (E : ι → Set Z) (Y : Set ι)
    (U T : Set Z) : Prop where
  side : Side U u
  holds : ∀ i ∈ Y, Disjoint (E i) U
  edge : ∀ i ∈ Y, (E i ∩ closure U) ∩ D ⊆ T

def nearSides {ι : Type} (W : ι → Set (Set Z)) (U : Set Z) (Y J : Set ι) (i : ι) :=
  {V : Set Z | (V ∈ W i ∧ opposite (opposite V) = V ∧ ∃ j ∈ J, opposite V ∈ W j) ∨ (i ∈ Y ∧ V = U)}

variable {ι : Type} {D U V T : Set Z} {u : Z} {J Y : Set ι} {R : ι → ι → Prop} {E : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι}

theorem inter_side (a : Layout D R E W) (m : u ∈ D) (hit : ∀ i, u ∈ E i)
    (h : V ∈ W i) (y : opposite V ∈ W j) : Side V u := by
  have c : u ∈ closure V := not_not.mp (disjoint_left.mp (a.avoids j _ y) (hit j))
  exact (a.tight _ _ h _ m (hit i) c).1

theorem near_finite (a : Layout D R E W) (U : Set Z) (Y J : Set ι) (i : ι) :
    (nearSides W U Y J i).Finite :=
  ((a.finite i).insert U).subset fun _ h => h.elim (fun m => Or.inr m.1) (fun m => Or.inl m.2)

theorem near_flip (p : i ∈ J) (v : V ∈ nearSides W U Y J i) :
    V = U ∨ ∃ j ∈ J, opposite V ∈ nearSides W U Y J j := by
  rcases v with ⟨h,e,j,m,b⟩|⟨_,z⟩
  · exact Or.inr ⟨j,m,Or.inl ⟨b,by rw [e],i,p,by rw [e]; exact h⟩⟩
  exact Or.inl z

theorem Root.valid (g : Root D u E Y U T) (a : Layout D R E W) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (v : V ∈ nearSides W U Y J i) : Side V u := by
  rcases v with ⟨h,_,j,_,w⟩|⟨_,rfl⟩
  · exact inter_side a m hit h w
  exact g.side

theorem Root.avoid (g : Root D u E Y U T) (a : Layout D R E W) (J : Set ι) (i : ι) :
    Disjoint (E i) (⋃₀ nearSides W U Y J i) := by
  apply disjoint_sUnion_right.mpr
  rintro V (h|⟨j,rfl⟩)
  · exact a.avoids i V h.1
  exact g.holds i j

theorem Root.cover (g : Root D u E Y U T) (a : Layout D R E W)
    (t : sparse D T R E) (J : Set ι) (i : ι) :
    (E i ∩ closure (⋃₀ nearSides W U Y J i)) ∩ D ⊆ T := by
  rw [(near_finite a U Y J i).closure_sUnion]
  rintro x ⟨⟨y,z⟩,m⟩
  obtain ⟨V,⟨v,_⟩|⟨p,rfl⟩,w⟩ := mem_iUnion₂.mp z
  · exact a.cover t i ⟨⟨y,closure_mono (subset_sUnion_of_mem v) w⟩,m⟩
  exact g.edge _ p ⟨⟨y,w⟩,m⟩

end
end Tame.Clear
end

/-! ## Intrexagon.RootChoice -/
section

/-!
# Turning away from an immovable central side
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {ι : Type} {D U V T B : Set Z} {u : Z} {J Y : Set ι}
  {R : ι → ι → Prop} {E : ι → Set Z} {W : ι → Set (Set Z)} {i j : ι}

theorem nested_overlap (a : Side U u) (t : sector u U ≤ sector u V) : Overlap V U u := by
  apply mem_closure_iff_frequently.mpr
  exact ((mem_closure_iff_frequently.mp a.touch).and_eventually (sector_le.mp t)).mono
    fun _ h => ⟨h.2 h.1,h.1⟩

theorem Root.escape (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (J : Set ι) (i : ι) :
    ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ nearSides W U Y J i) := by
  obtain ⟨r,p,d⟩ := Metric.mem_nhds_iff.mp (f.op.mem_nhds m)
  apply escapes q (hit i) (mem_ball_self p) isOpen_ball (f.small i p d)
    (square_exterior u p).nonempty
  exact (inter_subset_inter Subset.rfl d).trans (g.cover a t J i)

theorem Root.choose (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (fin : J.Finite) (start : (Y ∩ J).Nonempty) :
    ∃ i ∈ J, Side (⋃₀ nearSides W U Y J i) u ∧
      sector u U ≤ sector u (⋃₀ nearSides W U Y J i) := by
  let S := nearSides W U Y J
  let s := {V | V ∈ ⋃ i ∈ J, S i ∧ sector u U ≤ sector u V}
  have finite : s.Finite :=
    (fin.biUnion (fun i _ => near_finite a U Y J i)).subset fun _ h => h.1
  obtain ⟨j,y,k⟩ := start
  have nz : U ∈ s := ⟨mem_iUnion₂.mpr ⟨j,k,Or.inr ⟨y,rfl⟩⟩,le_rfl⟩
  obtain ⟨V,v,b⟩ := finite.exists_maximalFor (sector u) _ ⟨U,nz⟩
  obtain ⟨i,w,h⟩ := mem_iUnion₂.mp v.1
  have z := g.valid a m hit h
  refine ⟨i,w,Side.star (near_finite a U Y J i) (fun _ r => g.valid a m hit r) h ?_,
    v.2.trans (sector_le.mpr (Eventually.of_forall (fun _ r => subset_sUnion_of_mem h r)))⟩
  intro L l
  rcases near_flip w l with rfl|⟨r,n,e⟩
  · exact nested_overlap g.side v.2
  by_contra no
  have inc : sector u V < sector u (opposite L) := by
    refine sector_strict z.op no ?_
    exact (g.escape a f t q m hit J i).mono fun x p =>
      ⟨fun k => p (subset_closure (subset_sUnion_of_mem h k)),
        fun k => p (closure_mono (subset_sUnion_of_mem l) k)⟩
  exact inc.not_ge (b ⟨mem_iUnion₂.mpr ⟨r,n,e⟩,v.2.trans inc.le⟩ inc.le)

theorem near_closed (t : sector u U ≤ sector u V) :
    ∀ᶠ x in 𝓝 u, x ∈ closure U → x ∈ closure V := by
  obtain ⟨O,b,o,m⟩ := _root_.mem_nhds_iff.mp (sector_le.mp t)
  have e : O ∩ U ⊆ V := fun _ h => b h.1 h.2
  filter_upwards [o.mem_nhds m] with x y using fun z =>
    closure_mono e (o.inter_closure ⟨y,z⟩)

theorem Root.unblocked_step (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (fin : J.Finite) (start : (Y ∩ J).Nonempty)
    (O : Set Z) (o : O ∈ 𝓝 u) :
    ∃ i ∈ J, ¬ Overlap U (E i) u ∧ ∃ G : Z ≃ₜ Z, Move O (E i) (G '' E i)
      (closure U ∪ closure (⋃₀ nearSides W U Y J i)) G ∧ u ∉ G '' E i := by
  obtain ⟨i,w,b,h⟩ := g.choose a f t q m hit fin start
  obtain ⟨ρ,p,v⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (f.op.mem_nhds m) (inter_mem o (near_closed h)))
  have s : ball u ρ ⊆ D := fun _ y => (v y).1
  have r : ball u ρ ⊆ O := fun _ y => (v y).2.1
  obtain ⟨B,z⟩ := b.port.disk isClosed_closure subset_closure q p
  obtain ⟨G,l⟩ := z.tight (f.comp i).isClosed (g.avoid a J i) (f.small i p s)
    ((inter_subset_inter Subset.rfl s).trans (g.cover a t J i))
  have c : Tip.Supported G u ρ := fun x n => (l.off x (not_lt.mpr n)).here
  have block : ¬ Overlap U (E i) u := by
    intro x
    obtain ⟨z,⟨j,y⟩,a'⟩ := ((mem_closure_iff_frequently.mp x).and_eventually (sector_le.mp h)).exists
    exact disjoint_left.mp (g.avoid a J i) y (a' j)
  refine ⟨i,w,block,G,⟨l.approx,(lift_ball l.approx p c).mono r,
    fun x n => l.off x (fun y => n (r y)),rfl,?_⟩,?_⟩
  · intro x y k
    by_cases e : x ∈ ball u ρ
    · exact (l.remain x y (k.elim ((v (c.stays e)).2.2) id)).2
    exact l.off x e
  intro n
  exact (l.fewer ⟨n,b.touch⟩).2 (mem_of_mem_nhds z.nb)

end
end Tame.Clear
end

/-! ## Intrexagon.RootRun -/
section

/-!
# Keeping earlier bands out of later supports
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def PairFixed (A B : Set Z) (G H : Z ≃ₜ Z) :=
  ∀ x ∈ A, ∀ y ∈ B, G x = H y → Engulf.Germ G x ∧ Engulf.Germ H y

structure Run {ι : Type} (O : Set Z) (u : Z) (E : ι → Set Z) (Y J : Set ι)
    (R : ι → ι → Prop) (U : Set Z) (G : ι → Z ≃ₜ Z) : Prop where
  step : ∀ i, Move O (E i) (G i '' E i) (closure U) (G i)
  off : ∀ i ∉ J, G i = Homeomorph.refl Z
  clear : ∀ i ∈ Y ∩ J, u ∉ G i '' E i
  keeps : ∀ i ∈ J, ∀ j ∈ J, R i j → PairFixed (E i) (E j) (G i) (G j)

variable {ι : Type} {D U V T B : Set Z} {u : Z} {J Y : Set ι}
  {R : ι → ι → Prop} {E : ι → Set Z} {W : ι → Set (Set Z)} {i j : ι}
variable {O A C L : Set Z} {G H : Z ≃ₜ Z}

theorem PairFixed.symm (p : PairFixed A B G H) : PairFixed B A H G :=
  fun _ h _ k e => (p _ k _ h e.symm).symm

theorem Move.weaken (g : Move O A B L G) (h : O ⊆ C) : Move C A B L G :=
  ⟨g.approx,g.lift.mono h,fun _ n => g.off _ (fun y => n (h y)),g.image,g.fix⟩

theorem Move.germ_image (g : Move O A B L G) {x} (n : G x ∉ O) : Engulf.Germ G x :=
  g.off x (fun m => n (by rw [G.injective (g.off _ n).here]; exact m))

theorem Root.pair (a : Layout D R E W) (_m : i ∈ J) (n : j ∈ J) (r : R i j)
    (g : Move O (E i) (G '' E i) (closure U ∪ closure (⋃₀ nearSides W U Y J i)) G)
    (h : Move (O \ G '' E i) (E j) (H '' E j) (closure U) H) :
    PairFixed (E i) (E j) G H := by
  intro x p y q e
  have z : Engulf.Germ H y :=
    h.germ_image (fun b => b.2 (e ▸ mem_image_of_mem _ p))
  have l : G x = y := e.trans z.here
  obtain ⟨V,w,vj,dual⟩ := a.facing i j r
  have e0 : opposite (opposite V) = V := by unfold opposite at *; rw [dual,compl_compl]
  have v : V ∈ nearSides W U Y J i := Or.inl ⟨w,e0,j,n,vj⟩
  have cv : y ∈ closure V := not_not.mp (disjoint_left.mp (a.avoids j _ vj) q)
  exact ⟨g.fix _ p (Or.inr (l.symm ▸ closure_mono (subset_sUnion_of_mem v) cv)),z⟩

theorem Run.empty (O : Set Z) (u : Z) (E : ι → Set Z)
    (R : ι → ι → Prop) (U : Set Z) (h : ¬ (Y ∩ J).Nonempty) :
    Run O u E Y J R U (fun _ => Homeomorph.refl Z) := by
  refine ⟨?_,fun _ _ => rfl,fun i m => (h ⟨i,m⟩).elim,?_⟩
  · intro i
    rw [show (Homeomorph.refl Z) '' E i = E i from Set.image_id _]
    exact Move.refl _ _ _
  exact fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

open Classical in
theorem Run.insert (a : Layout D R E W) (sym : ∀ ⦃i j⦄, R i j → R j i)
    (ir : ∀ i, ¬ R i i) (m : i ∈ J)
    (g : Move O (E i) (G '' E i) (closure U ∪ closure (⋃₀ nearSides W U Y J i)) G)
    (removed : u ∉ G '' E i) {N : ι → Z ≃ₜ Z}
    (h : Run (O \ G '' E i) u E Y (J \ {i}) R U N) :
    Run O u E Y J R U (Function.update N i G) := by
  constructor
  · intro j
    by_cases z : j = i
    · subst j
      rw [Function.update_self]
      exact g.restrict subset_union_left
    rw [Function.update_of_ne z]
    exact (h.step j).weaken sdiff_subset
  · intro j n
    rw [Function.update_of_ne (show j ≠ i from fun e => n (e.symm ▸ m))]
    exact h.off _ (fun v => n v.1)
  · intro j n
    by_cases z : j = i
    · subst j
      rw [Function.update_self]
      exact removed
    rw [Function.update_of_ne z]
    exact h.clear _ ⟨n.1,n.2,z⟩
  intro j y k z r
  by_cases l : j = i
  · subst j
    have n : k ≠ i := fun e => ir i (e ▸ r)
    rw [Function.update_self,Function.update_of_ne n]
    exact Root.pair a m z r g (h.step k)
  rw [Function.update_of_ne l]
  by_cases n : k = i
  · subst k
    rw [Function.update_self]
    exact (Root.pair a m y (sym r) g (h.step j)).symm
  rw [Function.update_of_ne n]
  exact h.keeps _ ⟨y,l⟩ _ ⟨z,n⟩ r

theorem Root.pinned (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (sym : ∀ ⦃i j⦄, R i j → R j i) (ir : ∀ i, ¬ R i i)
    (fin : J.Finite) (o : O ∈ 𝓝 u) : ∃ N, Run O u E Y J R U N ∧
      ∀ i, Overlap U (E i) u → N i = Homeomorph.refl Z := by
  classical
  induction J using (measure (fun S : Set ι => S.ncard)).wf.induction generalizing O with
  | h J ih =>
    by_cases w : (Y ∩ J).Nonempty
    · obtain ⟨i,z,no,G,b,r⟩ := g.unblocked_step a f t q m hit fin w O o
      have cp := (f.comp i).image G.continuous
      have d : J \ {i} ⊂ J := ⟨sdiff_subset,fun p => (p z).2 rfl⟩
      obtain ⟨N,y,pin⟩ := ih _ (ncard_lt_ncard d fin) fin.sdiff
        (inter_mem o (cp.isClosed.isOpen_compl.mem_nhds r))
      refine ⟨_,y.insert a sym ir z b r,?_⟩
      intro j k
      have ne : j ≠ i := fun eq => no (eq ▸ k)
      rw [Function.update_of_ne ne]
      exact pin j k
    exact ⟨_,Run.empty O u E R U w,fun _ _ => rfl⟩

end
end Tame.Clear
end

/-! ## Intrexagon.Ejection -/
section

/-!
# Progress on the marked fiber with stationary germs at surviving pairs
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Still (f : ℝ → Strip) (I : Set ℝ) (M : Strip ≃ₜ Strip) (s : ℝ) :=
  ∀ᶠ t in 𝓝[I] s, M (f t) = f t

structure Eject (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) (F : Set Strip)
    (u : Z) (B : Set ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  thin : ∀ v, Thin (M ∘ f) I v
  removes : ∀ s ∈ I, (M (f s)).2 = u → s ∉ B ∧ Still f I M s
  keeps : ∀ s ∈ I, ∀ t ∈ I, R s t → (M (f s)).2 = (M (f t)).2 →
    Still f I M s ∧ Still f I M t

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D O : Set Z}
  {s t δ : ℝ} {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {A B : Set ℝ} {N : Strip ≃ₜ Strip}

theorem Still.at_point (h : Still f I M s) (m : s ∈ I) : M (f s) = f s :=
  h.self_of_nhdsWithin m

theorem Still.trans (h : Still f I M s) (g : Still (M ∘ f) I N s) :
    Still f I (M.trans N) s := by
  filter_upwards [h,g] with t a b using b.trans a

theorem Eject.refl (q : ∀ v, Thin f I v) (R : ℝ → ℝ → Prop) (F : Set Strip) (u : Z)
    (z : ∀ s ∈ visits f I u, s ∉ B) :
    Eject f I R F u B (Homeomorph.refl Strip) := by
  have e (s) : Still f I (Homeomorph.refl Strip) s := Eventually.of_forall fun _ => rfl
  exact ⟨(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,fun _ => rfl,fun _ _ => rfl,
    q,fun s h y => ⟨z s ⟨h,y⟩,e _⟩,fun _ _ _ _ _ _ => ⟨e _,e _⟩⟩

theorem Eject.trans (m : Eject f I R F u B M) (n : Eject (M ∘ f) I R F u A N) :
    Eject f I R F u (B ∪ A) (M.trans N) := by
  refine ⟨m.approx.trans n.approx,fun x => (n.height _).trans (m.height x),
    Level.fixed_trans m.fixed n.fixed,n.thin,?_,?_⟩
  · intro s a e
    obtain ⟨v,y⟩ := n.removes s a e
    have eq : (M (f s)).2 = u := (congrArg Prod.snd (y.at_point a)).symm.trans e
    obtain ⟨w,z⟩ := m.removes s a eq
    exact ⟨not_or.mpr ⟨w,v⟩,z.trans y⟩
  intro s a t b r e
  obtain ⟨v,w⟩ := n.keeps s a t b r e
  have eq : (M (f s)).2 = (M (f t)).2 :=
    (congrArg Prod.snd (v.at_point a)).symm.trans (e.trans (congrArg Prod.snd (w.at_point b)))
  obtain ⟨x,y⟩ := m.keeps s a t b r eq
  exact ⟨x.trans v,y.trans w⟩

theorem Eject.visits (m : Eject f I R F u B M) :
    visits (M ∘ f) I u ⊆ visits f I u := by
  rintro s ⟨a,y⟩
  exact ⟨a,(congrArg Prod.snd ((m.removes _ a y).2.at_point a)).symm.trans y⟩

variable {ι : Type*} {h : Profile ι} {G : ι → Z ≃ₜ Z} {i : ι}

theorem Placed.still (p : Placed D h G M) (c : ContinuousOn f I)
    (m : s ∈ I) (l : ∀ᶠ v in 𝓝[I] s, h.gate i (f v).1 = 1)
    (e : Engulf.Germ (G i) (f s).2) : Still f I M s := by
  filter_upwards [l,(c.snd s m).eventually e] with t w k
  exact Prod.ext (p.height _) ((p.plateau _ _ w).trans k)

theorem Placed.still_out (p : Placed D h G M) (c : ContinuousOn f I)
    (m : s ∈ I) (n : (f s).2 ∉ closure D) : Still f I M s := by
  filter_upwards [(c.snd s m).preimage_mem_nhdsWithin
    (isClosed_closure.isOpen_compl.mem_nhds n)] with v w
  exact p.outside _ (fun q => w (subset_closure q))

end
end Tame.Clear
end

/-! ## Intrexagon.SpatialEject -/
section

/-!
# Lifting a clearing run off a reserved part of the fiber
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def withinBands (R : ℝ → ℝ → Prop) (W : Set ℝ) (s t : ℝ) := s ∈ W ∧ t ∈ W ∧ R s t

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip}
  {D K O T : Set Z} {s t δ : ℝ} {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {ι : Type} {A : ι → Set ℝ} {h : Profile ι} {G : ι → Z ≃ₜ Z}
  {i j : ι}
variable {U : Set Z} {B W : Set ℝ} {Y J : Set ι}

/-- Lift a run once for all choices of reserved bands. A conflicting pair is
either controlled by the run, stationary on both bands, or protected by the closed side. -/
theorem Stage.eject (a : Stage f I (withinBands R W) F D A h)
    (g : Run O u (fun i => Tip.shadow f (A i)) Y J (links (Needed (withinBands R W) A)) U G)
    (w : ∀ i ∈ J, A i ⊆ W)
    (target : ∀ i, (A i ∩ B).Nonempty → i ∈ Y ∩ J) (touch : u ∈ closure U)
    (c : ContinuousOn f I) (hI : OrdConnected I) (q : ∀ x, Thin f I x)
    (d : closure O ⊆ D) (m : u ∈ D) (p : Placed O h G M)
    (protect : ∀ i j, ∀ s ∈ A i, ∀ t ∈ A j, R s t → G i (f s).2 = G j (f t).2 →
      (i ∈ J ∧ j ∈ J) ∨ (G i = Homeomorph.refl Z ∧ G j = Homeomorph.refl Z) ∨
      G i (f s).2 ∈ closure U) :
    Eject f I R F u B M ∧ ∀ s ∈ visits f I u, s ∉ W → Still f I M s := by
  have k : O ⊆ D := subset_closure.trans d
  have stay (x : Strip) : (M x).2 ∈ D ↔ x.2 ∈ D :=
    stays_in_patch (fun x m => p.outside x (fun v => m (k v)))
  have y := p.safe (fun x v t => a.safe _ v (k t))
  have keep : ∀ s ∈ I, ∀ t ∈ I, R s t → (M (f s)).2 = (M (f t)).2 →
      Still f I M s ∧ Still f I M t := by
    intro s ms t mt r e
    have eq : (f s).2 ∈ D ↔ (f t).2 ∈ D := by rw [← stay,e,stay]
    by_cases z : (f s).2 ∈ D
    · obtain ⟨i,l,v⟩ := a.locate s ms z
      obtain ⟨j,n,u⟩ := a.locate t mt (eq.mp z)
      have si := p.plateau i (f s) (v.self_of_nhdsWithin ms)
      have tj := p.plateau j (f t) (u.self_of_nhdsWithin mt)
      have e' := si.symm.trans (e.trans tj)
      suffices Germ (G i) (f s).2 ∧ Germ (G j) (f t).2 from
        ⟨p.still c ms v this.1,p.still c mt u this.2⟩
      rcases protect i j s l t n r e' with ⟨hi,hj⟩|⟨hi,hj⟩|z
      · exact g.keeps i hi j hj (Or.inl ⟨s,l,t,n,w _ hi l,w _ hj n,r⟩)
          _ ⟨s,l,rfl⟩ _ ⟨t,n,rfl⟩ e'
      · rw [hi,hj]
        exact ⟨Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩
      exact ⟨(g.step i).fix _ ⟨s,l,rfl⟩ z,(g.step j).fix _ ⟨t,n,rfl⟩ (e' ▸ z)⟩
    exact ⟨p.still_out c ms (fun n => z (d n)),p.still_out c mt (fun n => z (eq.mpr (d n)))⟩
  have sw : Sweep f I R F O ∅ M := by
    refine ⟨p.approx,p.height,y,p.outside,fun _ => a.chart k p,?_⟩
    intro s hs t ht r e
    obtain ⟨v,n⟩ := keep s hs t ht r e
    exact ⟨v.at_point hs,n.at_point ht,notMem_empty _⟩
  refine ⟨⟨p.approx,p.height,y,sw.thin q hI,?_,keep⟩,?_⟩
  · intro s hs z
    obtain ⟨i,l,v⟩ := a.locate s hs ((stay _).mp (z.symm ▸ m))
    have e := (p.plateau i (f s) (v.self_of_nhdsWithin hs)).symm.trans z
    exact ⟨fun n => g.clear _ (target _ ⟨s,l,n⟩) ⟨_,⟨s,l,rfl⟩,e⟩,
      p.still c hs v ((g.step i).fix _ ⟨s,l,rfl⟩ (e.symm ▸ touch))⟩
  rintro s ⟨hs,e⟩ n
  obtain ⟨i,l,v⟩ := a.locate s hs (e.symm ▸ m)
  refine p.still c hs v ?_
  rw [g.off _ (fun a => n (w _ a l))]
  exact Eventually.of_forall fun _ => rfl

theorem thin_join {X : Type} [TopologicalSpace X] {P Q : Set X}
    (a : Graph.Thin P) (b : Graph.Thin Q) : Graph.Thin (P ∪ Q) := by
  obtain ⟨H,c,v⟩ := a
  obtain ⟨K,d,w⟩ := b
  apply Graph.thin_of_boxes (Sum.elim H K)
  rintro x (m|m)
  · obtain ⟨i,y⟩ := mem_iUnion.mp (v m)
    exact ⟨Sum.inl i,y,c i⟩
  obtain ⟨i,y⟩ := mem_iUnion.mp (w m)
  exact ⟨Sum.inr i,y,d i⟩

theorem Stage.pinned [Finite ι] (a : Stage f I (withinBands R W) F D A h)
    (r : Root D u (fun i => Tip.shadow f (A i)) Y U T) (z : Graph.Thin T)
    (hit : ∀ i, u ∈ Tip.shadow f (A i)) (ir : ∀ s, ¬ R s s)
    {f₀ : ℝ → Strip} (same : ∀ i, EqOn f f₀ (A i))
    (e : Graph.Thin (bad f₀ I R)) (m : D ∈ 𝓝 u) (J : Set ι) (p : 0 < δ) :
    ∃ O, closure O ⊆ D ∧ SmallSet O δ ∧
      ∃ G, Run O u (fun i => Tip.shadow f (A i)) Y J (links (Needed (withinBands R W) A)) U G ∧
      ∀ i, Overlap U (Tip.shadow f (A i)) u → G i = Homeomorph.refl Z := by
  obtain ⟨ρ,v,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  have pos := lt_min v (half_pos p)
  let O := ball u (min ρ (δ / 2))
  have d : closure O ⊆ D :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall (min_le_left _ _)).trans j)
  refine ⟨O,d,(small_ball u p).mono (ball_subset_ball (min_le_right _ _)),?_⟩
  have r' : Root D u (fun i => Tip.shadow f (A i)) Y U (T ∪ bad f₀ I R) :=
    ⟨r.side,r.holds,fun i v => (r.edge i v).trans subset_union_left⟩
  obtain ⟨_,l,_⟩ := renew D (Needed (withinBands R W) A) _ a.spatial a.valid
  refine r'.pinned l a.spatial (a.sparse ?_) (thin_join z e) (mem_of_mem_nhds m)
    hit (fun _ _ p => Or.symm p) ?_ (toFinite J) (ball_mem_nhds _ pos)
  · intro i j s ms t mt r x es et
    rw [same i ms] at es
    rw [same j mt] at et
    exact Or.inr ⟨s,a.sub i ms,t,a.sub j mt,r.2.2,es,et⟩
  intro i p
  obtain ⟨s,v,_⟩ := hit i
  exact ir s ((a.necessary i i p s v s v).elim (fun x => x.2.2) (fun x => x.2.2))

/-- Read the same gates at the original height or at the boundary height. -/
def Profile.clamp (h : Profile ι) (φ : ℝ → ℝ) (cφ : Continuous φ) : Profile ι where
  gate i x := h.gate i (φ x)
  cont i := (h.cont i).comp cφ
  bound i _ := h.bound i _
  dis i j n _ := h.dis i j n _

end
end Tame.Clear
end

/-! ## Intrexagon.Reserve -/
section

/-!
# Preparing the reserved time neighborhood and the target bands
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Reserve (f : ℝ → Strip) (I B : Set ℝ) (b : ℝ) (u : Z) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  miss : b ∉ B
  core : ∀ᶠ t in 𝓝[I] b, (f t).2 ∈ closure U
  edge : ∀ s ∈ visits f I u, s ∈ B →
    ∀ᶠ t in 𝓝[I] s, (f t).2 ∉ U ∧ ((f t).2 ∈ closure U → (f t).2 ∈ T)

variable {f : ℝ → Strip} {I B : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {T U : Set Z}
  {u : Z} {s t δ : ℝ}
variable {b : ℝ}

theorem stable_above {g : ℝ → ℝ} {z : ℝ} (c : ContinuousOn g I)
    (gap : ∀ x ∈ visits f I u, g x ≠ z) : StableRank f I {x | z < g x} u := by
  intro x m
  rcases (gap x m).lt_or_gt with h|h
  · exact ((c x m.1).eventually (gt_mem_nhds h)).mono fun _ l => iff_of_false l.not_gt h.not_gt
  exact ((c x m.1).eventually (lt_mem_nhds h)).mono fun _ l => iff_of_true l h

theorem Thin.windows {P : ℝ → Prop} (q : Thin f I u) (c : ContinuousOn f I)
    (j : InjOn f I) (k : IsCompact I) (m : b ∈ visits f I u)
    (cl : IsClosed B) (miss : b ∉ B) (core : ∀ᶠ t in 𝓝[I] b, P t) :
    ∃ W z, b ∉ W ∧ StableRank f I W u ∧
      (∀ x ∈ visits f I u, x ∉ W → x ∉ B ∧ ∀ᶠ y in 𝓝[I] x, (f y).1 < z ∧ P y) ∧
      ∀ x ∈ W, (f x).1 < (f b).1 ∨ z < (f x).1 := by
  obtain ⟨D,sub,o,db⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (cl.isOpen_compl.mem_nhds miss) (eventually_nhdsWithin_iff.mp core))
  obtain ⟨ε,p,h⟩ := Tip.localize (v := f b) (p := fun i => i ∈ D) k c
    (fun _ mi a => mem_nhdsWithin_of_mem_nhds (o.mem_nhds ((j mi m.1 a).symm ▸ db)))
  obtain ⟨ρ,⟨v,k⟩,free⟩ := q.free k c j (f b).1 p
  let d (x : ℝ) := |(f x).1 - (f b).1|
  refine ⟨{x | ρ < d x},(f b).1 + ρ,by simpa [d] using v.le,
    stable_above ((c.fst.sub continuousOn_const).abs) (fun _ mx => free _ mx.1 mx.2),?_,?_⟩
  · intro x mx nx
    have l := lt_of_le_of_ne (le_of_not_gt nx) (free x mx.1 mx.2)
    have dx := h x mx.1 (by
      rw [Prod.dist_eq,m.2,mx.2,dist_self,Real.dist_eq]
      exact max_lt (l.trans k) p)
    have low : (f x).1 < (f b).1 + ρ := by linarith [(abs_lt.mp l).2]
    refine ⟨(sub dx).1,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds dx),
      (c.fst x mx.1).eventually (gt_mem_nhds low)] with y iy dy ly using ⟨ly,(sub dy).2 iy⟩
  intro x a
  rcases lt_abs.mp (show ρ < |(f x).1 - (f b).1| from a) with y|y
  · exact Or.inr (by linarith)
  exact Or.inl (by linarith)

def AwayUniform (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) (b : ℝ) (u : Z) :=
  ∀ W, b ∉ W → StableRank f I W u → UniformAt f I (withinBands R W) u


end
end Tame.Clear
end

/-! ## Intrexagon.AwayRanks -/
section

/-!
# Two stable ranks outside a reserved neighborhood of the cut
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

variable {f : ℝ → Strip} {F : Set Strip} {T : Set Z} {s t δ : ℝ} {u : Z} {x : Strip}
  {M : Strip ≃ₜ Strip}
variable {P Q V W B : Set ℝ} {b e : ℝ}

theorem split_stable (h : SplitAt s b t P Q) {i} (k : i ∈ Icc s t) (n : i ≠ b) :
    ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ P ↔ i ∈ P) ∧ (x ∈ Q ↔ i ∈ Q) := by
  suffices ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ Ico s b ↔ i ∈ Ico s b) ∧ (x ∈ Ioc b t ↔ i ∈ Ioc b t) by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact this
    exact this.mono fun _ m => m.symm
  rcases n.lt_or_gt with l|l
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)]
      with x a p using ⟨iff_of_true ⟨a.1,p⟩ ⟨k.1,l⟩,iff_of_false (fun h => p.not_gt h.1)
        (fun h => l.not_gt h.1)⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds l)]
    with x a p using ⟨iff_of_false (fun h => p.not_gt h.2) (fun h => l.not_gt h.2),
      iff_of_true ⟨p,a.2⟩ ⟨l,k.2⟩⟩

theorem away_adverse (k : Pieces f (Icc s t) P Q) (d : Disjoint P Q)
    (g : WeakErrors f (Icc s t) P Q)
    (stable : ∀ i ∈ visits f (Icc s t) u, i ≠ b →
      ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ P ↔ i ∈ P) ∧ (x ∈ Q ↔ i ∈ Q)) :
    AwayUniform f (Icc s t) (adverse f P Q) b u := by
  intro W m w
  have z (i) (e : i ∈ visits f (Icc s t) u) :
      ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ P ∩ W ↔ i ∈ P ∩ W) ∧ (x ∈ Q ∩ W ↔ i ∈ Q ∩ W) := by
    by_cases l : i ∈ W
    · filter_upwards [stable i e (fun eq => m (eq ▸ l)),w i e] with x r y using
        ⟨and_congr r.1 y,and_congr r.2 y⟩
    filter_upwards [w i e] with x y
    exact ⟨iff_of_false (fun u => l (y.mp u.2)) (fun u => l u.2),
      iff_of_false (fun u => l (y.mp u.2)) (fun u => l u.2)⟩
  have e : withinBands (adverse f P Q) W = adverse f (P ∩ W) (Q ∩ W) := by
    ext x y
    simp only [withinBands,adverse,mem_inter_iff]
    tauto
  rw [e]
  have j : Pieces f (Icc s t) (P ∩ W) (Q ∩ W) :=
    ⟨k.comp,k.cont,k.inj,fun _ a => k.first a.1,fun _ a => k.last a.1⟩
  exact weak_uniform j (d.mono inter_subset_left inter_subset_left)
    (fun i a => (z i a).mono fun _ v => v.1) (fun i a => (z i a).mono fun _ v => v.2)
    (fun _ a _ b => g.cones _ a.1 _ b.1)


end
end Tame.Clear
end

/-! ## Intrexagon.EjectedData -/
section

/-!
# Persistence of the ordinary guard data under a fiber ejection
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot} {M : Strip ≃ₜ Strip}
variable {B : Set ℝ} {u : Z} {S : ℝ → ℝ → Prop}

theorem SameView.still (h : SameView J K p f D i) (v : Still f D M i) :
    SameView J K p (M ∘ f) D i := by
  filter_upwards [v,h] with x n m using (congrArg Prod.snd n).trans m

theorem HalfFrame.ejected (h : HalfFrame f A b C e P Q F)
    (g : Eject f (Icc A C) S F u B M) (n : M (f b) = f b) :
    HalfFrame (M ∘ f) A b C e P Q F := by
  refine ⟨h.cut,h.div,h.tk.mapped M,g.thin,h.closed,h.slab,fun z => h.avoid (locked_image g.fixed z).2,
    fun _ m z => h.locked _ m (locked_image g.fixed z).2,?_,?_⟩
  · intro i mi v
    obtain ⟨eq,z⟩ := locked_image g.fixed v
    simp only [Function.comp_apply,eq,n]
    exact h.room.1 _ mi z
  intro i mi v
  obtain ⟨eq,z⟩ := locked_image g.fixed v
  simp only [Function.comp_apply,eq,n]
  exact h.room.2 _ mi z

theorem Traced.ejected (h : Traced J K p f D P Q)
    (k : Pieces f D P Q) (g : Eject f D (adverse f P Q) F u B M) :
    Traced J K p (M ∘ f) D P Q := by
  intro i mi j mj l z
  have v : (f j).1 < (f i).1 := by simpa only [Function.comp_apply,g.height] using l
  obtain ⟨y,x⟩ := g.keeps _ (k.last mj) _ (k.first mi) ⟨mj,mi,v⟩ z.symm
  simp only [Function.comp_apply,y.at_point (k.last mj),x.at_point (k.first mi)] at z
  have s := h _ mi _ mj v z
  exact ⟨s.aligned,s.off,s.weak,s.high.still x,s.low.still y⟩

theorem CutFiber.ejected (h : CutFiber J K p f D P Q b)
    (nz : ordinate J K p b ≠ 0) (g : Eject f D S F (f b).2 B M) (n : M (f b) = f b) :
    CutFiber J K p (M ∘ f) D P Q b := by
  refine ⟨fun z => (nz z).elim,?_⟩
  intro _ i mi a
  simp only [Function.comp_apply,n] at a
  obtain ⟨x,y⟩ := h.2 nz i mi (g.visits (show i ∈ visits (M ∘ f) D (f b).2 from ⟨mi,a⟩)).2
  refine ⟨x.still (g.removes _ mi a).2,?_⟩
  intro j mj z l
  simp only [Function.comp_apply,n,g.height] at z l
  exact y _ mj (g.visits (show j ∈ visits (M ∘ f) D (f b).2 from ⟨mj,z⟩)).2 l

theorem OrdinaryData.ejected (h : OrdinaryData J K p L t R A b C f P Q F)
    (nz : ordinate J K p b ≠ 0)
    (g : Eject f (Icc A C) (adverse f P Q) F (f b).2 B M) (n : M (f b) = f b) :
    OrdinaryData J K p L t R A b C (M ∘ f) P Q F := by
  have v := h.frame.ejected g n
  have tr := h.traces.ejected h.frame.tk g
  have mt : t ∈ Icc A C := by
    rcases h.endpoints with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact right_mem_Icc.mpr h.target.lt.le
    exact left_mem_Icc.mpr h.target.tr.le
  have pin : (M ∘ f) t ∈ F ∨ t ∈ Q :=
    h.pin.imp_left fun y => (show (M ∘ f) t = f t from g.fixed y).symm ▸ y
  have diff : ((M ∘ f) b).2.2 ≠ 0 → ((M ∘ f) t).2 ≠ ((M ∘ f) b).2 := by
    rw [show (M ∘ f) b = f b from n]
    exact fun z e => h.apart z (g.visits ⟨mt,e⟩).2
  refine ⟨h.target,h.survey,h.dust,h.endpoints,h.source,v,pin,?_,diff,tr,tr.errors v.tk h.dust.sparse,h.fiber.ejected nz g n⟩
  rintro pin' ⟨i,⟨mi,j,mj,l,e⟩,hit⟩
  obtain ⟨zt,pt⟩ := locked_image g.fixed pin'
  have z : (M ∘ f) t = f t := zt
  have k := h.frame.tk
  have a : (f j).1 < (f i).1 := by simpa only [Function.comp_apply,g.height] using l
  obtain ⟨y,x⟩ := g.keeps _ (k.last mj) _ (k.first mi) ⟨mj,mi,a⟩ e.symm
  rw [z] at hit
  simp only [Function.comp_apply,y.at_point (k.last mj),x.at_point (k.first mi)] at e hit
  exact h.center pt ⟨i,⟨mi,j,mj,a,e⟩,hit⟩

end
end Tame.Level
end

/-! ## Intrexagon.EjectFamily -/
section

/-!
# Iterating the supported moves over a compact target
-/
namespace Tame.Level
open Set Filter Topology Metric Flow Turn Stack Clear Engulf
noncomputable section
variable {b δ : ℝ} {f : ℝ → Strip} {I P Q D B : Set ℝ} {F : Set Strip}
  {M N : Strip ≃ₜ Strip} {u : Z}

/-- One finite cover works at either end of a passage.  The set X
specifies the germs that must stay fixed.  The set E is the half-space
that must stay fixed in the one-sided cases, and is empty otherwise. -/
def Stays (f : ℝ → Strip) (I : Set ℝ) (M : Strip ≃ₜ Strip) (X : Set ℝ) :=
  ∀ x ∈ X, Still f I M x

variable {X : Set ℝ} {E G : Set Strip}

theorem Stays.trans (h : Stays f I M X) (k : Stays (M ∘ f) I N X) :
    Stays f I (M.trans N) X := fun x m => (h x m).trans (k x m)

theorem free_follows {S : ℝ → ℝ → Prop}
    (fr : Clear.Free f I F u) (e : Eject f I S G u B M) : Clear.Free (M ∘ f) I F u := by
  intro i m k
  exact fr _ (e.visits m) (by rwa [Function.comp_apply,(e.removes i m.1 m.2).2.at_point m.1] at k)

theorem _root_.Tame.Clear.Eject.restrict {S : ℝ → ℝ → Prop}
    (e : Eject f I S F u B M) (sub : G ⊆ F) : Eject f I S G u B M :=
  ⟨e.approx,e.height,e.fixed.mono sub,e.thin,e.removes,e.keeps⟩

/-- A local removal can be made after any earlier legal motion. -/
def ReservedAt (f : ℝ → Strip) (I P Q : Set ℝ) (b : ℝ) (X : Set ℝ) (E : Set Strip) (B : Set ℝ) :=
  ∀ {M : Strip ≃ₜ Strip} {F : Set Strip} {D : Set ℝ},
    Eject f I (adverse f P Q) F (f b).2 D M → Stays f I M X →
    ∀ {G : Set Strip} {δ : ℝ}, IsClosed G → Clear.Free (M ∘ f) I G (f b).2 →
    0 < δ → ∃ N, Stack.Small N δ ∧
      Eject (M ∘ f) I (adverse f P Q) (G ∪ E) (f b).2 B N ∧ Stays (M ∘ f) I N X

/-- Choose the bands before making any moves. A subsequent visit still
has its original germ, so all three alternatives remain available. -/
theorem reserve_bands {s t : ℝ} {W : Set ℝ} {U T : Set Z}
    (a : UniformAt f (Icc s t) (withinBands (adverse f P Q) W) (f b).2)
    (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (bad_set : Graph.Thin (bad f (Icc s t) (adverse f P Q)))
    (side : Side U (f b).2) (thinT : Graph.Thin T) (cl : IsClosed B)
    (H : Set ℝ) (subH : H ⊆ W)
    (edge : ∀ x ∈ visits f (Icc s t) (f b).2, x ∈ B →
      ∀ᶠ y in 𝓝[Icc s t] x, y ∈ H ∧ (f y).2 ∉ U ∧ ((f y).2 ∈ closure U → (f y).2 ∈ T))
    (cover : ∀ x ∈ visits f (Icc s t) (f b).2,
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ H) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, ∀ z ∈ H, adverse f P Q z y ∨ adverse f P Q y z → (f y).2 ∈ closure U) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ W ∧ ((f y).2 = (f b).2 → ∃ᶠ j in 𝓝[Icc s t] y, (f j).2 ∈ U)))
    (pin : b ∈ X) (st : ∀ i ∈ X, i ∈ Icc s t ∧ i ∉ W ∧ (f i).2 = (f b).2)
    (φ : ℝ → ℝ) (cφ : Continuous φ) (agrees : ∀ i ∈ Icc s t, φ (f i).1 = (f i).1)
    (outside : ∀ y ∉ E, φ y.1 = y.1) (base : ∀ y ∈ E, φ y.1 = (f b).1) :
    ReservedAt f (Icc s t) P Q b X E B := by
  intro M F D e kept K δ closed free p
  let I := Icc s t
  let u := (f b).2
  let R := adverse f P Q
  let f' := M ∘ f
  have c' : ContinuousOn f' I := M.continuous.comp_continuousOn c
  let pinned := {y ∈ W | (f y).2 = u → ∃ᶠ j in 𝓝[I] y, (f j).2 ∈ U}
  let protectedSet := {y | ∀ z ∈ H, R z y ∨ R y z → (f y).2 ∈ closure U}
  let good (A : Set ℝ) := ((A ⊆ H ∨ A ⊆ pinned) ∨ A ⊆ protectedSet) ∧
    ((A ∩ B).Nonempty → ∀ y ∈ A, y ∈ H ∧ (f y).2 ∉ U ∧ ((f y).2 ∈ closure U → (f y).2 ∈ T))
  have ready (x) (m : x ∈ visits f I u) : ∃ V ∈ 𝓝[I] x, ∀ A ⊆ V, good A := by
    by_cases d : x ∈ B
    · exact ⟨_,edge x m d,fun _ a =>
        ⟨.inl (.inl (fun _ y => (a y).1)),fun _ _ y => a y⟩⟩
    have off : Bᶜ ∈ 𝓝[I] x := mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds d)
    obtain ⟨V,v,w⟩ : ∃ V ∈ 𝓝[I] x, (V ⊆ H ∨ V ⊆ pinned) ∨ V ⊆ protectedSet := by
      rcases cover x m with a|a|a
      · exact ⟨H,a,.inl (.inl Subset.rfl)⟩
      · exact ⟨protectedSet,a,.inr Subset.rfl⟩
      exact ⟨pinned,a,.inl (.inr Subset.rfl)⟩
    refine ⟨_,inter_mem v off,fun A a => ⟨?_,fun ⟨_,y,z⟩ => ((a y).2 z).elim⟩⟩
    have sub := a.trans inter_subset_left
    exact w.imp (Or.imp sub.trans sub.trans) sub.trans
  obtain ⟨ι,fin,A,h,ρ,pos,stage,ha,same,seed⟩ := a.seeded l c c'
    (M.injective.injOn.comp j (mapsTo_univ _ _)) (e.thin u) closed free e.visits
    (fun _ m => (e.removes _ m.1 m.2).2) good ready
  have hit (i) : u ∈ Tip.shadow f' (A i) := by
    obtain ⟨x,m,nb⟩ := seed i
    have xi := mem_of_mem_nhdsWithin m.1 nb
    exact ⟨x,xi,(congrArg Prod.snd (same i xi)).trans m.2⟩
  let Y := {i | (A i ∩ B).Nonempty}
  let J := {i | A i ⊆ H ∨ A i ⊆ pinned}
  have active (i) (n : i ∈ J) : A i ⊆ W := n.elim (fun v => v.trans subH) (fun v => v.trans (sep_subset _ _))
  have mark (i) (m : i ∈ Y) (x) (mx : x ∈ A i) :
      x ∈ H ∧ (f' x).2 ∉ U ∧ ((f' x).2 ∈ closure U → (f' x).2 ∈ T) := by
    rw [same i mx]
    exact (ha i).2 m x mx
  have root : Root (ball u ρ) u (fun i => Tip.shadow f' (A i)) Y U T := by
    refine ⟨side,?_,?_⟩
    · intro i n
      apply disjoint_left.mpr
      rintro _ ⟨s,k,rfl⟩
      exact (mark i n s k).2.1
    rintro i n _ ⟨⟨⟨s,k,rfl⟩,v⟩,_⟩
    exact (mark i n s k).2.2 v
  obtain ⟨O,d,sm,G,g,k⟩ := stage.pinned root thinT hit
    (fun _ v => lt_irrefl _ v.2.2) same bad_set (ball_mem_nhds _ pos) J p
  have cross {i j : ι} {x y : ℝ} (il : x ∈ A i) (jl : y ∈ A j) (r : R x y ∨ R y x)
      (hi : i ∈ J) (hj : j ∉ J) : G i = Homeomorph.refl Z ∨ (f' y).2 ∈ closure U := by
    rw [same j jl]
    rcases hi with b|b
    · exact .inr (((ha j).1.resolve_left hj) jl x (b il) r)
    obtain ⟨v,mv,nb⟩ := seed i
    have freq := (b (mem_of_mem_nhdsWithin mv.1 nb)).2 mv.2
    have cv := c.snd v mv.1
    rw [ContinuousWithinAt,mv.2] at cv
    exact .inl (k i (isClosed_closure.mem_of_frequently_of_tendsto ((freq.and_eventually nb).mono
      (fun s a => subset_closure (show (f s).2 ∈ U ∩ Tip.shadow f' (A i) from
        ⟨a.1,s,a.2,congrArg Prod.snd (same i a.2)⟩))) cv))
  let h' := h.clamp φ cφ
  have high : Clear.Stage f' I (withinBands R W) (K \ E) (ball u ρ) A h' := by
    refine ⟨stage.spatial,stage.comparisons,stage.sub,?_,?_⟩
    · intro s ms r
      obtain ⟨j,b,k⟩ := stage.locate _ ms r
      refine ⟨j,b,?_⟩
      filter_upwards [self_mem_nhdsWithin,k] with t mt eq
      exact (congrArg (h.gate j) (show φ (f' t).1 = (f' t).1 by
        rw [show (f' t).1 = (f t).1 from e.height _,agrees _ mt])).trans eq
    intro y my n j
    exact (congrArg (h.gate j) (outside _ my.2)).trans (stage.safe _ my.1 n j)
  obtain ⟨N,y⟩ := h'.place (fun i => (g.step i).lift)
  have anchor (i) (m : i ∈ X) : i ∈ visits f' I u := by
    obtain ⟨mi,_,v⟩ := st i m
    exact ⟨mi,(congrArg Prod.snd ((kept _ m).at_point mi)).trans v⟩
  have fix : EqOn N id E := by
    intro t mt
    obtain ⟨mb,nb,_⟩ := st b pin
    obtain ⟨i,ix,v⟩ := stage.locate b mb ((anchor b pin).2.symm ▸ mem_ball_self pos)
    have off : i ∉ J := fun v => nb (active i v ix)
    have k : h'.gate i t.1 = 1 := (congrArg (h.gate i)
      ((base _ mt).trans (e.height _).symm)).trans (v.self_of_nhdsWithin mb)
    exact Prod.ext (y.height t) ((y.plateau i t k).trans (by rw [g.off i off]; rfl))
  have target (i) (n : (A i ∩ B).Nonempty) : i ∈ Y ∩ J :=
    ⟨n,.inl (fun _ v => (mark i n _ v).1)⟩
  obtain ⟨l,j⟩ := high.eject g active target side.touch c' ordConnected_Icc e.thin d (mem_ball_self pos) y (by
    intro i j s l t n r eq
    by_cases hi : i ∈ J
    · by_cases hj : j ∈ J
      · exact .inl ⟨hi,hj⟩
      rcases cross l n (.inl r) hi hj with w|w
      · exact .inr (.inl ⟨w,g.off j hj⟩)
      exact .inr (.inr (by rw [eq,g.off j hj]; exact w))
    by_cases hj : j ∈ J
    · rcases cross n l (.inr r) hj hi with w|w
      · exact .inr (.inl ⟨g.off i hi,w⟩)
      exact .inr (.inr (by rw [g.off i hi]; exact w))
    exact .inr (.inl ⟨g.off i hi,g.off j hj⟩))
  refine ⟨N,short_in_patch y.height y.outside p sm,⟨l.approx,l.height,?_,l.thin,l.removes,l.keeps⟩,
    fun i m => j i (anchor i m) (st i m).2.1⟩
  rintro t (v|v)
  · exact (em (t ∈ E)).elim (fun a => fix a) (fun a => l.fixed ⟨v,a⟩)
  exact fix v


/-- Only the anchor b must be fixed and there is no extra half-space. -/
theorem reserve_one {s t : ℝ} {W : Set ℝ} {U T : Set Z}
    (a : UniformAt f (Icc s t) (withinBands (adverse f P Q) W) (f b).2)
    (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (bad_set : Graph.Thin (bad f (Icc s t) (adverse f P Q)))
    (side : Side U (f b).2) (thinT : Graph.Thin T) (cl : IsClosed B)
    (mb : b ∈ Icc s t) (bv : b ∉ W)
    (H : Set ℝ) (subH : H ⊆ W)
    (edge : ∀ x ∈ visits f (Icc s t) (f b).2, x ∈ B →
      ∀ᶠ y in 𝓝[Icc s t] x, y ∈ H ∧ (f y).2 ∉ U ∧ ((f y).2 ∈ closure U → (f y).2 ∈ T))
    (cover : ∀ x ∈ visits f (Icc s t) (f b).2,
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ H) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, ∀ z ∈ H, adverse f P Q z y ∨ adverse f P Q y z → (f y).2 ∈ closure U) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ W ∧ ((f y).2 = (f b).2 → ∃ᶠ j in 𝓝[Icc s t] y, (f j).2 ∈ U)))
    : ReservedAt f (Icc s t) P Q b {b} ∅ B :=
  reserve_bands a l c j bad_set side thinT cl H subH edge cover rfl
    (by rintro _ rfl; exact ⟨mb,bv,rfl⟩) id continuous_id (fun _ _ => rfl)
    (fun _ _ => rfl) (by simp)

def ReservedCover (f : ℝ → Strip) (I P Q : Set ℝ) (b : ℝ) (X : Set ℝ) (E : Set Strip) (B : Set ℝ) :=
  ∀ i ∈ B, i ∈ visits f I (f b).2 → ∃ V ∈ 𝓝 i, ReservedAt f I P Q b X E V

/-- Choose the cover on the original fiber. Ejections create no new
visits there, so the same cover suffices after every preceding motion. -/
theorem ReservedCover.compact (v : ReservedCover f I P Q b X E B)
    (c : ContinuousOn f I) (cp : IsCompact I) (k : IsCompact B) :
    ReservedAt f I P Q b X E B := by
  have avoid (Y : Set ℝ) (h : ∀ x ∈ visits f I (f b).2, x ∉ Y) :
      ReservedAt f I P Q b X E Y := by
    intro M F D e a G δ cg fr p
    exact ⟨Homeomorph.refl _,fun _ => (dist_self _).trans_lt p,
      Eject.refl e.thin _ _ _ (fun _ y => h _ (e.visits y)),fun _ _ => Eventually.of_forall fun _ => rfl⟩
  apply k.induction_on (p := ReservedAt f I P Q b X E)
  · exact avoid _ (fun _ _ => notMem_empty _)
  · intro A B sub h M F D m a G δ cg fr p
    obtain ⟨N,w,e,r⟩ := h m a cg fr p
    exact ⟨N,w,⟨e.approx,e.height,e.fixed,e.thin,fun i hi y =>
      ⟨fun z => (e.removes i hi y).1 (sub z),(e.removes i hi y).2⟩,e.keeps⟩,r⟩
  · intro A B g h M F D m a G δ cg fr p
    obtain ⟨N,w,e,r⟩ := g m a cg fr (half_pos p)
    have u := (m.restrict (empty_subset _)).trans (e.restrict (empty_subset _))
    have fg := free_follows fr e
    obtain ⟨L,w',e',r'⟩ := h u (a.trans r) cg fg (half_pos p)
    exact ⟨_,small_pair w w',e.trans e',r.trans r'⟩
  intro i h
  by_cases y : i ∈ visits f I (f b).2
  · obtain ⟨V,n,g⟩ := v i h y
    exact ⟨V,mem_nhdsWithin_of_mem_nhds n,g⟩
  exact ⟨_,mem_nhdsWithin_of_mem_nhds ((visits_compact cp c _).isClosed.isOpen_compl.mem_nhds y),
    avoid (visits f I (f b).2)ᶜ (fun _ m bad => bad m)⟩

theorem ReservedCover.start (v : ReservedCover f I P Q b {b} ∅ B)
    (h : Pieces f I P Q) (thin : ∀ u, Thin f I u)
    (cf : IsClosed F) (fr : Clear.Free f I F (f b).2) (k : IsCompact B) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ Eject f I (adverse f P Q) F (f b).2 B M ∧ Still f I M b := by
  have r := Eject.refl (B:=∅) thin (adverse f P Q) ∅ (f b).2 (fun _ _ => notMem_empty _)
  obtain ⟨M,w,g,a⟩ := v.compact h.cont h.comp k
    r (fun _ _ => Eventually.of_forall fun _ => rfl) cf fr pos
  rw [union_empty] at g
  exact ⟨M,w,g,a b rfl⟩

end
end Tame.Level

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Chord Tame.Placed Support Level
variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {B U₀ : Set ℝ} {u : Z} {U T : Set Z} {S : ℝ → ℝ → Prop}

theorem Reserve.available {s : ℝ} (r : Reserve f (Icc s t) B b (f b).2 U T) (z : IsClosed B)
    (mb : b ∈ Icc s t) (l : s < t) (c : ContinuousOn f (Icc s t))
    (j : InjOn f (Icc s t)) (q : ∀ x, Thin f (Icc s t) x)
    (e : Graph.Thin (bad f (Icc s t) (adverse f P Q)))
    (a : AwayUniform f (Icc s t) (adverse f P Q) b (f b).2) :
    ReservedAt f (Icc s t) P Q b {b} ∅ B := by
  obtain ⟨W,_,bv,o,k,_⟩ := Thin.windows (q _) c j isCompact_Icc ⟨mb,rfl⟩ z r.miss r.core
  exact reserve_one (a W bv o) l c j e r.side r.sparse z mb bv
    W Subset.rfl (by
      intro x mx bx
      have wx : x ∈ W := Classical.byContradiction fun n => (k x mx n).1 bx
      exact ((o x mx).mono fun _ h => h.mpr wx).and (r.edge x mx bx)) (by
      intro x mx
      by_cases wx : x ∈ W
      · exact .inl ((o x mx).mono fun _ h => h.mpr wx)
      exact .inr (.inl ((k x mx wx).2.mono fun _ h _ _ _ => h.2)))

def CanEject (f : ℝ → Strip) (I B : Set ℝ) (b : ℝ) (u : Z) :=
  IsClosed B ∧ ∃ U T, Reserve f I B b u U T

theorem eject_compact (h : OrdinaryData J K p L t R A b C f P Q F)
    (o : (f b).2.2 ≠ 0) (k : IsCompact B)
    (loc : ∀ i ∈ B, i ∈ visits f (Icc A C) (f b).2 →
      ∃ V ∈ 𝓝 i, CanEject f (Icc A C) V b (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ Eject f (Icc A C) (adverse f P Q) F (f b).2 B M ∧
      Still f (Icc A C) M b := by
  have mb := Ioo_subset_Icc_self h.frame.cut
  have fr : Free f (Icc A C) F (f b).2 := by
    intro i m l
    obtain rfl := h.frame.locked _ m.1 l
    exact h.apart o m.2
  refine ReservedCover.start ?_ h.frame.tk h.frame.thin h.frame.closed fr k pos
  intro i mi v
  obtain ⟨V,n,z,U,T,res⟩ := loc i mi v
  have sm := h.weak.small
  rw [← adverse_bad h.frame.tk] at sm
  exact ⟨V,n,res.available z mb (h.frame.cut.1.trans h.frame.cut.2)
    h.frame.tk.cont h.frame.tk.inj h.frame.thin sm
    (away_adverse h.frame.tk (split_disjoint h.frame.div) h.weak
      (fun _ m => split_stable h.frame.div m.1))⟩

end
end Tame.Clear
end

/-! ## Intrexagon.ContactPatch -/
section

/-!
# A weak contact remains weak in a full product of time neighborhoods
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {b e p i j : ℝ} {D : Set ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot}

theorem weak_patch (h : ¬ OrdinaryFull J K p j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (j,i), ¬ OrdinaryFull J K p w.1 w.2 := by
  obtain ⟨U,miss⟩ := not_forall.mp h
  let r : ℝ × ℝ → Chord.Data := fun w => (w.1,w.2,0,U)
  have c : Continuous r := by unfold r; fun_prop
  have m : r (j,i) ∉ closure (differences J K p) := fun m => miss (fixed_iff.mpr m)
  filter_upwards [(c.tendsto (j,i)).eventually
    (isClosed_closure.isOpen_compl.eventually_mem m)] with w n v using n (fixed_iff.mp (v U))

theorem Bond.patch (h : Bond J K p j i) (n : ordinate J K p j ≠ 0)
    (a : ¬ OrdinaryFull J K p j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (j,i), proj J K p w.1 = proj J K p w.2 →
      proj J K p w.1 ∈ Graph.weak J K p (Graph.ordinary J K p) := by
  obtain ⟨l,v,f⟩ := h.low.near tendsto_const_nhds (continuous_fst.tendsto (j,i))
  obtain ⟨g,y,_⟩ := h.high.near tendsto_const_nhds (continuous_snd.tendsto (j,i))
  filter_upwards [l,g,v.eventually_lt y h.lt,f.snd_nhds.eventually_ne n,weak_patch a]
    with w k m p z e eq
  exact ⟨_,z,_,⟨k,m,eq,p⟩,e,rfl⟩

theorem OrdinaryContact.patch (h : OrdinaryContact J K p f D i j) :
    ∃ H : Z ≃ₜ Z, ∃ m : ℝ, 0 ≤ m ∧
      ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
        Clear.Missing f H m w.1 w.2 ∧
          ((f w.1).2 = (f w.2).2 → (f w.1).2 ∈ Graph.weak J K p (Graph.ordinary J K p)) := by
  obtain ⟨a,d,n,e,y⟩ := h.cone
  refine ⟨Clear.frame a d e,n,Nat.cast_nonneg _,?_⟩
  have g := h.aligned.patch (h.aligned.on.trans_ne h.off) h.weak
  have eq : ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
      (f w.1).2 = proj J K p w.1 ∧ (f w.2).2 = proj J K p w.2 := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk h.low h.high
  filter_upwards [y,eq,g.filter_mono nhdsWithin_le_nhds] with w k b l
  exact ⟨k,fun x => b.1.symm ▸ l (b.1.symm.trans (x.trans b.2))⟩

end
end Tame.Level
end

/-! ## Intrexagon.CanEject -/
section

/-!
# A separator against both germs at the marked time
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Chord Tame.Placed Support Level
variable {A b C e p t i j : ℝ} {D : Set ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot}
variable {H : Z ≃ₜ Z} {U T : Set Z} {m : ℝ}

theorem can_of_windows {Y V : Set ℝ} (c : ContinuousOn f D)
    (cy : IsCompact Y) (sy : Y ⊆ D) (ny : Y ∈ 𝓝[D] b) (h : b ∈ D)
    (cv : IsCompact V) (sv : V ⊆ D) (nv : V ∈ 𝓝[D] i) (k : i ∈ D)
    (ne : i ≠ b) (eq : (f i).2 = (f b).2)
    (q : Graph.Thin T) (z : 0 ≤ m)
    (patch : ∀ s ∈ Y, ∀ t ∈ V, Missing f H m s t ∧
      ((f s).2 = (f t).2 → (f s).2 ∈ T)) :
    ∃ B ∈ 𝓝 i, CanEject f D B b (f b).2 := by
  have center : (f b).2 ∈ Tip.shadow f Y := ⟨b,mem_of_mem_nhdsWithin h ny,rfl⟩
  have outer : (f b).2 ∈ Tip.shadow f V := ⟨i,mem_of_mem_nhdsWithin k nv,eq⟩
  have cone : Cone (H '' Tip.shadow f Y) (H '' Tip.shadow f V) m := by
    rintro _ ⟨_,⟨s,a,rfl⟩,rfl⟩ _ ⟨_,⟨t,w,rfl⟩,rfl⟩
    exact (patch _ a _ w).1
  have ca : IsCompact (Tip.shadow f Y) := cy.image_of_continuousOn (c.snd.mono sy)
  have cb : IsCompact (Tip.shadow f V) := cv.image_of_continuousOn (c.snd.mono sv)
  obtain ⟨g,r⟩ := cone.tight z (lt_add_one _) (ca.image H.continuous) (cb.image H.continuous)
    ⟨_,mem_image_of_mem _ center⟩ ⟨_,mem_image_of_mem _ outer⟩
  obtain ⟨G,U,w⟩ := wall r
  have inc : Tip.shadow f Y ⊆ closure U := by
    rw [w.front.co]
    exact fun _ a => disjoint_left.mp w.front.safe a
  obtain ⟨O,o,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp nv
  have n : interior O ∩ ({b} : Set ℝ)ᶜ ∈ 𝓝 i :=
    inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr o))
      (isClosed_singleton.isOpen_compl.mem_nhds ne)
  obtain ⟨ρ,l,d⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
  refine ⟨closedBall i ρ,closedBall_mem_nhds _ l,isClosed_closedBall,U,T,
    (w.back.edge _ outer (inc center)).1,q,fun a => (d a).2 rfl,?_,?_⟩
  · filter_upwards [ny] with t v using inc ⟨t,v,rfl⟩
  intro s _ v
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (d v).1),self_mem_nhdsWithin]
    with t a y
  have mt : t ∈ V := sub ⟨interior_subset a,y⟩
  have vt : (f t).2 ∈ Tip.shadow f V := ⟨t,mt,rfl⟩
  refine ⟨disjoint_left.mp w.back.safe vt,?_⟩
  intro m
  obtain ⟨s,ms,e⟩ := (w.back.edge _ vt m).2.1
  exact e ▸ (patch s ms t mt).2 e

theorem can_weak (l : A < C) (c : ContinuousOn f (Icc A C))
    (h : b ∈ Icc A C) (k : i ∈ Icc A C) (ne : i ≠ b)
    (eq : (f i).2 = (f b).2) (q : Graph.SparsePlane J K p)
    (a : OrdinaryContact J K p f (Icc A C) i b) :
    ∃ B ∈ 𝓝 i, CanEject f (Icc A C) B b (f b).2 := by
  obtain ⟨H,m,z,e⟩ := a.patch
  rw [nhdsWithin_prod_eq] at e
  obtain ⟨S,s,T,t,v⟩ := mem_prod_iff.mp e
  obtain ⟨x,y,_,d,w,g⟩ := Tip.window l h (eventually_mem_set.mpr s)
  obtain ⟨x',y',_,d',w',g'⟩ := Tip.window l k (eventually_mem_set.mpr t)
  exact can_of_windows (H := H) c isCompact_Icc d w h isCompact_Icc d' w' k ne eq q z
    (fun i r j n => v (show (i,j) ∈ S ×ˢ T from ⟨g i r,g' j n⟩))

end
end Tame.Clear
end

/-! ## Intrexagon.ExteriorGuard -/
section

/-!
# Outer marks above the cut admit a separating graph
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

inductive GuardAt (J : Camera) (K : Knot) (p A b C : ℝ) :
    Set ℝ → Set ℝ → Set ℝ → Prop
  | forward {a} : a ∈ Ico A b → TerminalF J K p .plane (Icc A C) a b →
      GuardAt J K p A b C (Ico A b) (Ioc b C) (Icc A a)
  | backward {d D} : d ∈ Ioc b C → TerminalB J K p .plane D b d →
      Ico A C ⊆ D → (proj J K p C = proj J K p b → ordinate J K p C ≠ 0 → C ∈ D) →
      GuardAt J K p A b C (Ioc b C) (Ico A b) (Icc d C)

variable {A b C e p L t R ε δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip}
  {F : Set Strip} {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ}

theorem Guided.has_outer (h : Guided J K p A b C P Q) :
    ∃ Y, GuardAt J K p A b C P Q Y := by
  cases h with
  | forward a r => exact ⟨_,.forward a r⟩
  | backward d r s w => exact ⟨_,.backward d r s w⟩

theorem GuardAt.outer (h : GuardAt J K p A b C P Q Y) : IsCompact Y ∧ Y ⊆ P := by
  cases h with
  | forward a _ => exact ⟨isCompact_Icc,fun _ m => ⟨m.1,m.2.trans_lt a.2⟩⟩
  | backward d _ _ _ => exact ⟨isCompact_Icc,fun _ m => ⟨d.1.trans_le m.1,m.2⟩⟩

theorem GuardAt.weak (h : GuardAt J K p A b C P Q Y) (m : b ∈ Ioo A C)
    (n : ordinate J K p b ≠ 0) (iY : i ∈ Y) (g : Bond J K p b i) :
    ¬ OrdinaryFull J K p b i := by
  intro z
  have y : ordinate J K p i ≠ 0 := g.on.symm.trans_ne n
  cases h with
  | forward a r =>
    have l := iY.2.trans_lt a.2
    exact r.stop i ⟨iY.1,l.le.trans m.2.le⟩ b (Ioo_subset_Icc_self m)
      ⟨l,g.ordinary y z⟩ ⟨le_rfl,Or.inl (sub_le_sub_left iY.2 _)⟩
  | @backward d D md r s w =>
    have iD : i ∈ D := by
      rcases iY.2.eq_or_lt with e|l
      · subst i; exact w g.same.symm y
      exact s ⟨(m.1.trans md.1).le.trans iY.1,l⟩
    have a : StraddleF J K p .plane b i :=
      g.back.ordinary (by rwa [back_ordinate]) (ordinary_back z)
    exact r.containing (s ⟨m.1.le,m.2⟩) iD le_rfl iY.1 a

theorem OrdinaryData.outer_contact (h : OrdinaryData J K p L t R A b C f P Q F)
    (n : ordinate J K p b ≠ 0) (r : GuardAt J K p A b C P Q Y)
    (m : i ∈ Y) (e : (f i).2 = (f b).2) (l : (f b).1 < (f i).1) :
    OrdinaryContact J K p f (Icc A C) i b := by
  have mb := Ioo_subset_Icc_self h.frame.cut
  obtain ⟨x,y⟩ := h.fiber.2 n i (h.frame.tk.first (r.outer.2 m)) e
  have g := y b mb rfl l
  exact ⟨g,g.on.symm.trans_ne n,r.weak h.frame.cut n m g,x,(h.fiber.2 n b mb rfl).1⟩

def Capped (f : ℝ → Strip) (b : ℝ) (Y : Set ℝ) :=
  ∀ i ∈ Y, (f i).2 = (f b).2 → (f i).1 < (f b).1

theorem GuardAt.not_cut (r : GuardAt J K p A b C P Q Y) (m : i ∈ Y) : i ≠ b := by
  cases r with
  | forward a _ => exact (m.2.trans_lt a.2).ne
  | backward d _ _ _ => exact (d.1.trans_le m.1).ne'

theorem OrdinaryData.cap (h : OrdinaryData J K p L t R A b C f P Q F)
    (n : ordinate J K p b ≠ 0) (r : GuardAt J K p A b C P Q Y) (pos : 0 < δ) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
      OrdinaryData J K p L t R A b C (M ∘ f) P Q F ∧ Capped (M ∘ f) b Y := by
  have a := h.frame.tk
  have mi := r.outer.2.trans a.first
  have mb := Ioo_subset_Icc_self h.frame.cut
  have eq := (h.fiber.2 n b mb rfl).1.here mb
  have off : (f b).2.2 ≠ 0 := (congrArg Prod.snd eq).trans_ne n
  let B := {i ∈ Y | (f b).1 ≤ (f i).1}
  have k : IsCompact B := by
    exact r.outer.1.of_isClosed_subset
      ((a.cont.fst.mono mi).preimage_isClosed_of_isClosed r.outer.1.isClosed
        (isClosed_Ici (a := (f b).1))) (fun _ y => y.1)
  have loc (i) (m : i ∈ B) (v : i ∈ visits f (Icc A C) (f b).2) :
      ∃ V ∈ 𝓝 i, CanEject f (Icc A C) V b (f b).2 := by
    have ne := r.not_cut m.1
    have l := m.2.lt_of_ne (fun q => ne (a.inj v.1 mb (Prod.ext q.symm v.2)))
    exact can_weak (h.frame.cut.1.trans h.frame.cut.2) a.cont mb v.1 ne v.2 h.dust.sparse
      (h.outer_contact n r m.1 v.2 l)
  obtain ⟨M,sz,g,bg⟩ := eject_compact h off k loc pos
  have eb := bg.at_point mb
  refine ⟨M,g.approx,sz,g.fixed,h.ejected n g eb,?_⟩
  intro i m y
  simp only [Function.comp_apply,eb,g.height] at y ⊢
  exact lt_of_not_ge (fun z => (g.removes i (mi m) y).1 ⟨m,z⟩)

end
end Tame.Level
end

/-! ## Intrexagon.LineSupport -/
section

/-!
# A straight interior forces a joint supporting plane at a weak edge
-/
namespace Tame.Graph
open Set Filter Topology Placed Support Chord Level
noncomputable section

variable {a b d i j k l p m x M : ℝ} {J : Camera} {K : Knot} {T : Set ℝ}

theorem shear_collinear {x y z : Pt} (h : det (x-y) (z-y) = 0) (a b : ℝ) :
    det (shear a b x - shear a b y) (shear a b z - shear a b y) = 0 := by
  by_cases e : x = y
  · simp [e,det]
  obtain ⟨r,m⟩ := along_of_det (sub_ne_zero.mpr e) h
  rw [shear_eq,← map_sub,← map_sub,m,map_smul,det_turn,det_scale,det_self,mul_zero,neg_zero]

theorem on_line {X : ℝ → Pt} (neq : (X k).1 ≠ (X j).1)
    (h : ∀ u ∈ T, det (X k-X j) (X u-X j) = 0) :
    ∃ m d : ℝ, ∀ y ∈ T, (X y).2 = m*(X y).1+d := by
  let m := ((X k).2-(X j).2)/((X k).1-(X j).1)
  refine ⟨m,(X j).2-m*(X j).1,?_⟩
  intro y v
  have q := sub_eq_zero.mp (h y v)
  simp only [Prod.fst_sub,Prod.snd_sub] at q
  unfold m
  rw [← add_sub_assoc,add_sub_right_comm,← mul_sub,← sub_eq_iff_eq_add,
    div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr neq),mul_comm]
  exact q

end
end Tame.Graph
end

/-! ## Intrexagon.SlopingInterior -/
section

/-!
# The high side of a cone contact cannot be straight at a generic view
-/
namespace Tame.Graph
open Set Filter Topology Placed Support Chord Level
noncomputable section

variable {a b d i j k t l r p m x M : ℝ} {J : Camera} {K : Knot} {S T : Set ℝ}

theorem vertical_test (_hi : front J K p i) (same : proj J K p i = proj J K p j)
    (mj : j ∈ Ioo l r) (live : ∀ y ∈ Icc l r, front J K p y)
    (inj : InjOn (proj J K p) (Icc l r))
    (test : ∀ y ∈ Icc l r, ConeBound J K p M i y) :
    ∃ k ∈ Ioo l r, (proj J K p k).1 ≠ (proj J K p j).1 := by
  by_contra! bad
  obtain ⟨u,v,_,mem,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (Ioo_mem_nhds mj.1 mj.2)
  have t := sub.trans Ioo_subset_Icc_self
  have ff : ContinuousOn (proj J K p) (Icc u v) :=
    fun _ a => (view_ct (live _ (t a))).continuousWithinAt
  have f : InjOn (fun x => (proj J K p x).2) (Icc u v) := fun _ x _ y e =>
    inj (t x) (t y) (Prod.ext ((bad _ (sub x)).trans (bad _ (sub y)).symm) e)
  have hv := interval_cover ff.snd f (Icc_mem_nhds_iff.mp mem)
  obtain ⟨_,w,y,e,rfl⟩ := (straddle_of_nhds hv).1
  have q := test _ (t e)
  simp only [ConeBound,same,bad _ (sub e),sub_self,abs_zero,mul_zero,sub_nonpos] at q
  exact (not_lt_of_ge q) w

theorem listed_of_straight (a : Faithful J)
    (hi : front J K p i) (same : proj J K p i = proj J K p j)
    (ht : alt J K p i ≠ alt J K p j)
    (mj : j ∈ Ioo l r) (live : ∀ y ∈ Icc l r, front J K p y)
    (inj : InjOn (proj J K p) (Icc l r))
    (test : ∀ᶠ x in 𝓝 i, ∀ y ∈ Icc l r, ConeBound J K p M x y)
    (flat : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
      det (proj J K p x - proj J K p j) (proj J K p y - proj J K p j) = 0) :
    ∃ m d, {x | normal J m d x = normal J m d (K.curve p)} ∈ planes K ∧
      normal J m d (K.curve i) = normal J m d (K.curve p) := by
  obtain ⟨k,mk,diff⟩ := vertical_test hi same mj live inj test.self_of_nhds
  obtain ⟨m,d,line⟩ := on_line (X := proj J K p) diff (flat k (Ioo_subset_Icc_self mk))
  have cf : ContinuousOn (proj J K p) (Icc l r) :=
    fun _ e => (view_ct (live _ e)).continuousWithinAt
  have f : InjOn (fun x => (proj J K p x).1) (Icc l r) := by
    intro u x v y e
    change (proj J K p u).1 = (proj J K p v).1 at e
    exact inj x y (Prod.ext e (by rw [line _ x,line _ y,e]))
  have cover : ∀ᶠ x in 𝓝 (proj J K p i).1, ∃ u ∈ Icc l r, proj J K p u = (x,m*x+d) := by
    rw [same]
    filter_upwards [interval_cover cf.fst f mj] with x hx
    obtain ⟨t,mt,rfl⟩ := hx
    exact ⟨t,mt,Prod.ext rfl (line t mt)⟩
  have high (z) (v : z ∈ Ioo l r) :
      ∀ᶠ u in 𝓝 z, (proj J K p u).2 = m*(proj J K p u).1+d :=
    (eventually_mem_set.mpr (Icc_mem_nhds v.1 v.2)).mono line
  exact ⟨m,d,three_listed a hi (live _ (Ioo_subset_Icc_self mj))
    (live _ (Ioo_subset_Icc_self mk)) ht same diff (high j mj).self_of_nhds
    (high k mk).self_of_nhds (low_support hi cover test)
    ((high j mj).mono fun _ e => e.ge) ((high k mk).mono fun _ e => e.le)⟩

theorem reframe (f : Faithful J) (g : Bond J K p i j) (e : b ≠ 0)
    (mj : j ∈ Ioo l r) (live : ∀ u ∈ Icc l r, front J K p u)
    (inj : InjOn (proj J K p) (Icc l r))
    (flat : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, det (proj J K p x - proj J K p j)
      (proj J K p y - proj J K p j) = 0)
    (test : ∀ᶠ m in 𝓝 i, ∀ n ∈ Icc l r, ConeBound (look J a b) K p M m n) :
    ∃ m d, {x | normal (look J a b) m d x = normal (look J a b) m d (K.curve p)} ∈ planes K ∧
      normal (look J a b) m d (K.curve i) = normal (look J a b) m d (K.curve p) := by
  have eq : proj (look J a b) K p i = proj (look J a b) K p j := by
    rw [proj_look,proj_look,g.same]
  have h' : InjOn (proj (look J a b) K p) (Icc l r) := by
    intro m hm n hn y
    rw [proj_look,proj_look] at y
    exact inj hm hn ((undo a e).injective y)
  have line (m) (hm : m ∈ Icc l r) (n) (hn : n ∈ Icc l r) :
      det (proj (look J a b) K p m - proj (look J a b) K p j)
        (proj (look J a b) K p n - proj (look J a b) K p j) = 0 := by
    simp only [proj_look]
    exact shear_collinear (flat _ hm _ hn) _ _
  have fi : front (look J a b) K p i := g.low
  have ht : alt (look J a b) K p i ≠ alt (look J a b) K p j := g.lt.ne
  exact listed_of_straight (faithful_look f a e) fi eq ht mj live h' test line

theorem product_inner {P : ℝ → ℝ → Prop} (mj : j ∈ Ioo l r)
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), P w.1 w.2) :
    ∃ x z : ℝ, j ∈ Ioo x z ∧ Icc x z ⊆ Icc l r ∧
      ∀ᶠ m in 𝓝 i, ∀ n ∈ Icc x z, P m n := by
  rw [nhds_prod_eq] at h
  obtain ⟨S,s,T,u,y⟩ := mem_prod_iff.mp h
  obtain ⟨x,z,_,mem,box⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem u (Icc_mem_nhds mj.1 mj.2))
  exact ⟨x,z,Icc_mem_nhds_iff.mp mem,box.trans inter_subset_right,
    (eventually_mem_set.mpr s).mono fun m b n d =>
      y (show (m,n) ∈ S ×ˢ T from ⟨b,(box d).1⟩)⟩

theorem CleanPlane.reject (c : CleanPlane J K p) (f : Faithful J)
    (g : Bond J K p i j) (nz : ordinate J K p j ≠ 0) (weak : ¬ OrdinaryFull J K p i j)
    (mj : j ∈ Ioo l r) (live : ∀ u ∈ Icc l r, front J K p u)
    (inj : InjOn (proj J K p) (Icc l r))
    (flat : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, det (proj J K p x - proj J K p j)
      (proj J K p y - proj J K p j) = 0) : False := by
  obtain ⟨a,b,N,e,h⟩ := rational_test g.low g.high g.same weak
  obtain ⟨x,z,jm,sub,test⟩ := product_inner (P := ConeBound (look J a b) K p N) mj h
  obtain ⟨m,d,r,y⟩ := reframe (a := a) (b := b) (M := N) f g e jm
    (fun _ m => live _ (sub m)) (inj.mono sub) (fun _ h _ k => flat _ (sub h) _ (sub k)) test
  have oi : i ∈ ordinary J K p := g.on.trans_ne nz
  exact c.avoid a b e m d r i oi y

theorem CleanPlane.thick (c : CleanPlane J K p)
    (w : LineLaw J K p .plane)
    (g : Bond J K p i j) (nz : ordinate J K p j ≠ 0) (weak : ¬ OrdinaryFull J K p i j)
    (mj : j ∈ Ioo l r) (rl : r < l+1) (live : ∀ u ∈ Icc l r, front J K p u) :
    (interior (body J K p l r)).Nonempty := by
  by_contra bad
  have q := Ioo_subset_Icc_self mj
  have flat (x) (a : x ∈ Icc l r) (y) (b : y ∈ Icc l r) :
      det (proj J K p x - proj J K p j) (proj J K p y - proj J K p j) = 0 :=
    Section.collinear (convex_convexHull ℝ _) bad (in_body _ _ _ q)
      (in_body _ _ _ a) (in_body _ _ _ b)
  obtain ⟨k,n,km⟩ := ((Split.other w.split g.high (proj J K p j)).and_eventually
    (eventually_mem_set.mpr (Icc_mem_nhds mj.1 mj.2))).exists
  have ord : ¬ Distinguished J K p .plane (proj J K p j).2 := by
    rintro ⟨z,_⟩
    exact nz (z.resolve_right (by intro e; cases e))
  have inj := line_inj w (sub_ne_zero.mpr n) (fun _ => ord)
    (mj.1.trans mj.2) rl live (flat _ km)
  exact c.reject w.faithful g nz weak mj live inj flat

end
end Tame.Graph
end

/-! ## Intrexagon.GuardBody -/
section

/-!
# Convex exclusion over an ordinary terminal cut in either orientation
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {A b C e p L t R i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ}

theorem back_body (J : Camera) (K : Knot) (p l r : ℝ) :
    body J K.back (-p) (backwards r) (backwards l) = body J K p l r := by
  have e : proj J K.back (-p) = proj J K p ∘ backwards := funext (reverse_proj J K p)
  unfold body
  rw [e,image_comp,back_icc]

theorem StraddleF.ordinary (h : StraddleF J K p .plane a b) (n : ordinate J K p b ≠ 0) :
    OrdinaryFull J K p a b := by
  have r := StraddleB.ordinary h ((back_ordinate J K p b).trans_ne n)
  simpa only [back_twice,neg_neg,back_back] using ordinary_back r

theorem OrdinaryData.bounds (h : OrdinaryData J K p L t R A b C f P Q F) :
    L ≤ A ∧ C ≤ R := by
  rcases h.endpoints with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨le_rfl,h.target.tr.le⟩
  exact ⟨h.target.lt.le,le_rfl⟩

theorem OrdinaryData.live (h : OrdinaryData J K p L t R A b C f P Q F)
    (x) (m : x ∈ Icc A C) : front J K p x :=
  h.target.live _ (Icc_subset_Icc h.bounds.1 h.bounds.2 m)

theorem OrdinaryData.short (h : OrdinaryData J K p L t R A b C f P Q F)
    (m : l ∈ Icc A C) (n : r ∈ Icc A C) : r < l+1 :=
  h.target.small (h.bounds.1.trans m.1) (n.2.trans h.bounds.2)

theorem GuardAt.zone (h : GuardAt J K p A b C P Q Y) :
    ∃ l r, l < r ∧ P \ Y = Ioo l r ∧ (l = b ∨ r = b) := by
  cases h with
  | @forward a m _ =>
    refine ⟨a,b,m.2,?_,Or.inr rfl⟩
    ext x
    simp only [Set.mem_sdiff,mem_Ico,mem_Icc,mem_Ioo]
    exact ⟨fun q => ⟨lt_of_not_ge (fun l => q.2 ⟨q.1.1,l⟩),q.1.2⟩,
      fun q => ⟨⟨m.1.trans q.1.le,q.2⟩,fun y => q.1.not_ge y.2⟩⟩
  | @backward d _ m _ _ _ =>
    refine ⟨b,d,m.1,?_,Or.inl rfl⟩
    ext x
    simp only [Set.mem_sdiff,mem_Ioc,mem_Icc,mem_Ioo]
    exact ⟨fun q => ⟨q.1.1,lt_of_not_ge (fun l => q.2 ⟨l,q.1.2⟩)⟩,
      fun q => ⟨⟨q.1,q.2.le.trans m.2⟩,fun y => q.2.not_ge y.1⟩⟩

theorem GuardAt.opened (h : GuardAt J K p A b C P Q Y) : IsOpen (P \ Y) := by
  obtain ⟨_,_,_,e,_⟩ := h.zone
  rw [e]
  exact isOpen_Ioo

theorem GuardAt.protect (g : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (n : ordinate J K p b ≠ 0)
    (lr : l < r) (inc : Icc l r ⊆ insert b (P \ Y)) (mj : j ∈ Q)
    (above : ∀ i ∈ Icc l r, alt J K p j < alt J K p i) :
    proj J K p j ∉ interior (body J K p l r) := by
  have all : insert b P ⊆ Icc A C := insert_subset (Ioo_subset_Icc_self h.frame.cut) h.frame.tk.first
  have sub : Icc l r ⊆ Icc A C := inc.trans ((insert_subset_insert sdiff_subset).trans all)
  have live := fun x m => h.live x (sub m)
  have d := h.frame.tk.last mj
  have pj := (d.2.trans h.bounds.2).trans_lt h.target.rp
  have jp := h.target.pl.trans_le (add_le_add_left (h.bounds.1.trans d.1) _)
  have ml := inc (left_mem_Icc.mpr lr.le)
  have mr := inc (right_mem_Icc.mpr lr.le)
  have v := h.survey
  cases g with
  | @forward a m q =>
    have F : StraddleF J K p .plane a b := q.pair.active
    have al : a ≤ l := by
      rcases ml with e|⟨u,z⟩
      · exact m.2.le.trans_eq e.symm
      exact le_of_not_gt (fun y => z ⟨u.1,y.le⟩)
    have rb : r ≤ b := mr.elim (fun y => y.le) (fun y => y.1.2.le)
    have pa := h.target.pl.trans_le (add_le_add_left (h.bounds.1.trans m.1) _)
    have sep : SeparateLevels J K p .plane b j :=
      fun y => (n (y.1.resolve_right (by intro e; cases e))).elim
    exact (F.bond.exclusion (F.ordinary n) v.lines v.absent al lr rb mj.1 pj pa
      live (h.live _ d) above sep).self_of_nhds
  | @backward k D m q _ _ =>
    have bl : b ≤ l := ml.elim (fun y => y.ge) (fun y => y.1.1.le)
    have rk : r ≤ k := by
      rcases mr with e|⟨u,z⟩
      · exact e.le.trans m.1.le
      exact le_of_not_gt (fun y => z ⟨y.le,u.2⟩)
    have pk := (m.2.trans h.bounds.2).trans_lt h.target.rp
    rw [← back_body,← proj_backwards]
    have f := q.active.bond.back
    have B := ordinary_back (q.active.ordinary n)
    have sep : SeparateLevels J K.back (-p) .plane (backwards b) (backwards j) :=
      fun y => ((back_ordinate J K p b).trans_ne n (y.1.resolve_right (by intro e; cases e))).elim
    have up := back_lt_neg.mpr jp
    have pu := neg_lt_back_add.mpr pk
    have fj : front J K.back (-p) (backwards j) := by rw [front,back_ray]; exact h.live j d
    have high : ∀ i ∈ Icc (backwards r) (backwards l),
        alt J K.back (-p) (backwards j) < alt J K.back (-p) i := by
      intro i hi
      have y := above (backwards i) (by rw [← back_icc]; exact mem_image_of_mem _ hi)
      rw [← back_back i,alt,alt,back_ray,back_ray]
      exact y
    exact (f.exclusion B v.back.lines v.back.absent (sub_le_sub_left rk _)
      (sub_lt_sub_left lr _) (sub_le_sub_left bl _) (sub_lt_sub_left mj.2 _) up pu
      (back_live live) fj high sep).self_of_nhds

end
end Tame.Level
end

/-! ## Intrexagon.LowerRoom -/
section

/-!
# A uniform gap to low marks on the opposing side
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ} {H : Set Z}

def Shield (f : ℝ → Strip) (Q : Set ℝ) (u : Z) (z : ℝ) (H : Set Z) :=
  ∀ᶠ v in 𝓝 u, ∀ j ∈ Q, (f j).1 ≤ z → (f j).2 = v → v ∉ interior H

theorem compact_below {g : ℝ → ℝ} (c : IsCompact D) (v : ContinuousOn g D)
    (h : ∀ j ∈ D, g j < z) : ∃ x < z, ∀ j ∈ D, g j < x := by
  rcases D.eq_empty_or_nonempty with rfl|k
  · exact ⟨z-1,sub_lt_self _ one_pos,fun _ m => (notMem_empty _ m).elim⟩
  obtain ⟨j,m,y⟩ := c.exists_isMaxOn k v
  obtain ⟨x,l,a⟩ := exists_between (h j m)
  exact ⟨x,a,fun _ v => (y v).trans_lt l⟩

theorem OrdinaryData.last (h : OrdinaryData J K p L t R A b C f P Q F) :
    IsCompact (insert b Q) ∧ insert b Q ⊆ Icc A C := by
  obtain ⟨_,_,_,y,_⟩ := (Tip.intervals h.frame).2
  exact ⟨by rw [y]; exact isCompact_Icc,
    insert_subset (Ioo_subset_Icc_self h.frame.cut) h.frame.tk.last⟩

theorem OrdinaryData.higher_gap (h : OrdinaryData J K p L t R A b C f P Q F)
    (m : i ∈ P) (y : (f i).2 = (f b).2) :
    ∃ z > (f i).1, ∀ j ∈ insert b Q, (f j).2 = (f b).2 → (f j).1 ≤ z → (f j).1 < (f i).1 := by
  have h0 : i ≠ b := by
    rcases h.frame.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m.2.ne
    exact m.1.ne'
  have k := h.last.1.image_of_continuousOn (h.frame.tk.cont.mono h.last.2)
  have out : f i ∉ f '' insert b Q := by
    rintro ⟨j,v,e⟩
    obtain rfl := h.frame.tk.inj (h.last.2 v) (h.frame.tk.first m) e
    exact v.elim h0 (disjoint_left.mp (split_disjoint h.frame.div) m)
  obtain ⟨ρ,q,r⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.isClosed.isOpen_compl.mem_nhds out)
  refine ⟨(f i).1+ρ,lt_add_of_pos_right _ q,?_⟩
  intro j v g l
  by_contra! no
  have w : f j ∈ closedBall (f i) ρ := by
    rw [mem_closedBall,Prod.dist_eq,g,y,dist_self,max_le_iff,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr no)]
    exact ⟨by linarith,q.le⟩
  exact r w (mem_image_of_mem _ v)

theorem OrdinaryData.lower_bound (h : OrdinaryData J K p L t R A b C f P Q F)
    (n : ordinate J K p b ≠ 0) (m : i ∈ Icc A C) (y : (f i).2 = (f b).2)
    (g : ∀ j ∈ insert b Q, (f j).2 = (f b).2 → (f j).1 ≤ z → (f j).1 < (f i).1) :
    ∃ w < alt J K p i, ∀ᶠ v in 𝓝 (f b).2,
      ∀ j ∈ Q, (f j).1 ≤ z → (f j).2 = v → proj J K p j = v ∧ alt J K p j < w := by
  let D := {j ∈ insert b Q | (f j).1 ≤ z}
  have sub : D ⊆ Icc A C := fun _ a => h.last.2 a.1
  have c : IsCompact D := h.last.1.of_isClosed_subset
    ((h.frame.tk.cont.fst.mono h.last.2).preimage_isClosed_of_isClosed
      h.last.1.isClosed (isClosed_Iic (a := z))) (fun _ v => v.1)
  have k := visits_compact c (h.frame.tk.cont.mono sub) (f b).2
  have l (j) (v : j ∈ visits f D (f b).2) : alt J K p j < alt J K p i :=
    ((h.fiber.2 n i m y).2 j (sub v.1) v.2 (g j v.1.1 v.2 v.1.2)).lt
  have ct : ContinuousOn (alt J K p) (Icc A C) :=
    fun _ a => (alt_ct (h.live _ a)).continuousWithinAt
  obtain ⟨w,pos,v⟩ := compact_below k (ct.mono (fun _ m => sub m.1)) l
  have near (j) (mj : j ∈ D) (e : (f j).2 = (f b).2) :
      ∀ᶠ u in 𝓝[D] j, proj J K p u = (f u).2 ∧ alt J K p u < w := by
    have a := (h.fiber.2 n _ (sub mj) e).1
    filter_upwards [a.filter_mono (nhdsWithin_mono j sub),
      (ct.mono sub j mj).eventually (gt_mem_nhds (v j ⟨mj,e⟩))] with u p q using ⟨p.symm,q⟩
  obtain ⟨ρ,r,k⟩ := Tip.localize c (h.frame.tk.cont.snd.mono sub) near
  refine ⟨w,pos,?_⟩
  filter_upwards [ball_mem_nhds (f b).2 r] with u q j a l e
  subst u
  exact k _ ⟨mem_insert_of_mem _ a,l⟩ q

theorem GuardAt.shields (r0 : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (n : ordinate J K p b ≠ 0)
    (m : i ∈ Icc A C) (y : (f i).2 = (f b).2)
    (g : ∀ j ∈ insert b Q, (f j).2 = (f b).2 → (f j).1 ≤ z → (f j).1 < (f i).1) :
    ∃ V ∈ 𝓝 i, ∀ l r : ℝ, l < r → Icc l r ⊆ V → Icc l r ⊆ insert b (P \ Y) →
      Shield f Q (f b).2 z (body J K p l r) := by
  obtain ⟨w,q,t⟩ := h.lower_bound n m y g
  refine ⟨{x | w < alt J K p x},(alt_ct (h.live i m)).eventually (lt_mem_nhds q),?_⟩
  intro l r lr v s
  filter_upwards [t] with u a j b l e
  obtain ⟨q,p⟩ := a j b l e
  rw [← q]
  exact r0.protect h n lr s b (fun _ x => p.trans (v x))

def nearbyHull (p : ℝ → Z) (P : Set ℝ) (b s : ℝ) :=
  convexHull ℝ (p '' (P ∩ ball b (2 * dist s b)))

structure PushZone (f : ℝ → Strip) (P Q : Set ℝ) (z : ℝ) (u : Z)
    (Zon : ℝ → Set Z) (V : Set ℝ) (H : Set Z) (a : ℝ) : Prop where
  shape : Convex ℝ H
  thick : (interior H).Nonempty
  touch : u ∈ H
  rim : u ∉ interior H
  shield : Shield f Q u a H
  piece : ∀ i ∈ V, i ∈ P ∧ z < (f i).1 ∧ (f i).1 < a ∧ (f i).2 ∈ H ∧ H ⊆ Zon i

-- Restrict a single thick hull to the requested neighborhood. The ball
-- keeps it inside the allowed hull at every nearby parameter.
theorem OrdinaryContact.hull {U : Set ℝ} (cc : OrdinaryContact J K p f D i j)
    (tk : Pieces f D P Q) (tar : Target J K p L t R) (sub : D ⊆ Icc L R)
    (dust : Graph.CleanPlane J K p) (laws : LineLaw J K p .plane)
    (ib : i ≠ b) (w : U ∈ 𝓝 i) (inside : U ⊆ P) :
    ∃ l r, l < r ∧ Icc l r ⊆ U ∧ (interior (body J K p l r)).Nonempty ∧
      (f i).2 ∈ body J K p l r ∧
      ∀ᶠ k in 𝓝[D] i, k ∈ P ∧ (f k).2 ∈ body J K p l r ∧
        body J K p l r ⊆ nearbyHull (proj J K p) P b k := by
  obtain ⟨ρ,d0,d1⟩ := exists_between (lt_two_mul_self (dist_pos.mpr ib))
  obtain ⟨ε,pos,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem w (isOpen_ball.mem_nhds (show i ∈ ball b ρ from d0)))
  rw [Real.closedBall_eq_Icc] at s
  have li := sub_lt_self i pos
  have ir := lt_add_of_pos_right i pos
  have lr := li.trans ir
  have inc := (s.trans inter_subset_left).trans inside
  have whole := (inc.trans tk.first).trans sub
  have big := dust.thick laws cc.aligned cc.off cc.weak ⟨li,ir⟩
    (tar.small (whole (left_mem_Icc.mpr lr.le)).1 (whole (right_mem_Icc.mpr lr.le)).2)
    (fun _ e => tar.live _ (whole e))
  refine ⟨_,_,lr,s.trans inter_subset_left,big,?_,?_⟩
  · rw [cc.high.here (tk.first (inc ⟨li.le,ir.le⟩))]
    exact in_body _ _ _ ⟨li.le,ir.le⟩
  have ct : Continuous (fun x => 2 * dist x b) := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds li ir),cc.high,
    mem_nhdsWithin_of_mem_nhds ((ct.tendsto _).eventually (lt_mem_nhds d1))] with k m c e
  refine ⟨inc m,c.symm ▸ in_body _ _ _ m,convexHull_mono (image_mono ?_)⟩
  exact fun _ v => ⟨inc v,ball_subset_ball e.le (s v).2⟩

theorem Shield.push {u : Z} {Zon : ℝ → Set Z} (sh : Shield f Q u a H)
    (tk : Pieces f D P Q) (mi : i ∈ P) (mj : j ∈ Q) (e : (f j).2 = u)
    (lo : (f j).1 < (f i).1) (low : z < (f i).1) (high : (f i).1 < a)
    (c : Convex ℝ H) (big : (interior H).Nonempty) (touch : u ∈ H)
    (ne : ∀ᶠ k in 𝓝[D] i, k ∈ P ∧ (f k).2 ∈ H ∧ H ⊆ Zon k) :
    ∃ V ∈ 𝓝[D] i, ∃ H a, PushZone f P Q z u Zon V H a := by
  let V := {k ∈ P | z < (f k).1 ∧ (f k).1 < a ∧ (f k).2 ∈ H ∧ H ⊆ Zon k}
  refine ⟨V,?_,H,a,c,big,touch,sh.self_of_nhds j mj (lo.trans high).le e,sh,fun _ v => v⟩
  filter_upwards [ne,(tk.cont.fst i (tk.first mi)).eventually (Ioo_mem_nhds low high)]
    with k h w using ⟨h.1,w.1,w.2,h.2⟩

theorem GuardAt.push_zone (r0 : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (n : ordinate J K p b ≠ 0)
    (m : i ∈ P \ Y) (y : (f i).2 = (f b).2) (g : z < (f i).1)
    (mj : j ∈ Q) (e : (f j).2 = (f i).2) (lo : (f j).1 < (f i).1) :
    ∃ V ∈ 𝓝[Icc A C] i, ∃ H a,
      PushZone f P Q z (f b).2 (nearbyHull (proj J K p) P b) V H a := by
  have mi := h.frame.tk.first m.1
  have cc := h.traces _ m.1 _ mj lo e.symm
  obtain ⟨a,ia,gap⟩ := h.higher_gap m.1 y
  obtain ⟨W,w,ss⟩ := r0.shields h n mi y gap
  have ib : i ≠ b := by
    rcases h.frame.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m.1.2.ne
    exact m.1.1.ne'
  obtain ⟨l,r,lr,inc,big,touch,ne⟩ := cc.hull h.frame.tk h.target
    (Icc_subset_Icc h.bounds.1 h.bounds.2) h.dust h.survey.lines ib
    (inter_mem w (r0.opened.mem_nhds m)) (fun _ v => v.2.1)
  have shield := ss l r lr (inc.trans inter_subset_left)
    (fun _ v => mem_insert_of_mem _ (inc v).2)
  exact shield.push h.frame.tk m.1 mj (e.trans y) lo g ia
    (convex_convexHull ℝ _) big (y ▸ touch) ne

end
end Tame.Level
end

/-! ## Intrexagon.MadeBump -/
section

/-! # A supported change of one coordinate in an arbitrary direction -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
theorem along {d : U} (nd : d ≠ 0) :
    ∃ (Z : Submodule ℝ U) (L : U ≃L[ℝ] (ℝ × Z)),
      ∀ p, L.symm p = p.1 • d + p.2.val := by
  obtain ⟨l,h⟩ := SeparatingDual.exists_eq_one (R := ℝ) nd
  let i : ℝ →L[ℝ] U := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  have inv : RightInverse i l := by intro x; simp [i,h]
  exact ⟨_,ContinuousLinearEquiv.equivOfRightInverse l i inv,fun _ => rfl⟩

variable [ProperSpace U]

/-- Move parallel to a fixed vector using a bounded 1-Lipschitz height. -/
theorem move_along {f : U → ℝ} (l : ∀ x y, |f x - f y| ≤ dist x y)
    {r : ℝ} (t : 0 < r) (a : ∀ x, f x ∈ Icc 0 r) (v : U) (b : ‖v‖ < r) :
    ∃ E : U ≃ₜ U, Made E ∧ ∀ x, E x = x + (f x / r) • v := by
  by_cases n : v = 0
  · exact ⟨Homeomorph.refl _,made_refl _,fun _ => by simp [n]⟩
  have : FiniteDimensional ℝ U := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨Z,L,eq⟩ := along n
  let : ProperSpace Z := FiniteDimensional.proper ℝ Z
  let d (z : ℝ × Z) := f (L.symm z) / r
  have c : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using l x y).continuous
  have cd : Continuous d := (c.comp L.symm.continuous).div_const _
  have bd (z) : |d z| ≤ 1 := by
    unfold d
    rw [abs_of_nonneg (div_nonneg (a (L.symm z)).1 t.le)]
    exact (div_le_one t).mpr (a _).2
  have inc (x y : ℝ × Z) (e : x.2 = y.2) (h : x.1 < y.1) : x.1 + d x < y.1 + d y := by
    have q := l (L.symm x) (L.symm y)
    have u0 : dist (L.symm x) (L.symm y) = (y.1-x.1) * ‖v‖ := by
      rw [eq x,eq y,e,dist_add_right,dist_comm,dist_eq_norm,← sub_smul,
        norm_smul_of_nonneg (sub_nonneg.mpr h.le)]
    rw [u0] at q
    have u := (le_abs_self _).trans_lt (q.trans_lt
      (mul_lt_mul_of_pos_left b (sub_pos.mpr h)))
    have w := (div_lt_iff₀ t).mpr u
    rw [sub_div] at w
    unfold d
    linarith only [w]
  obtain ⟨H,m,q⟩ := Flow.rising_product cd bd inc
  let E := (L.toHomeomorph.trans H).trans L.symm.toHomeomorph
  have u (x) : E x = x + (f x / r) • v := by
    change L.symm (H (L x)) = _
    have k := eq (L x)
    rw [L.symm_apply_apply] at k
    rw [q,eq,add_smul]
    simp only [d,L.symm_apply_apply]
    rw [add_right_comm,← k]
  have h := (linear L).made
  exact ⟨E,(h.trans m).trans h.symm,u⟩

theorem bump {x y : U} {r : ℝ} (near : dist y x < r) :
    ∃ L : U ≃ₜ U, Made L ∧ L x = y ∧ ∀ z ∉ ball x r, L z = z := by
  let f (z : U) := max (r-dist z x) 0
  have pos := dist_nonneg.trans_lt near
  have lip (z w) : |f z - f w| ≤ dist z w := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,dist_comm z w]
    exact abs_dist_sub_le w z x
  have bd (z) : f z ∈ Icc 0 r :=
    ⟨le_max_right _ _,max_le (sub_le_self _ dist_nonneg) pos.le⟩
  obtain ⟨L,h,e⟩ := move_along lip pos bd (y-x) (by rwa [← dist_eq_norm])
  refine ⟨L,h,?_,fun z hz => ?_⟩
  · simp [e,f,max_eq_left pos.le,pos.ne']
  simp [e,f,max_eq_right (sub_nonpos.mpr (not_lt.mp (mt mem_ball.mpr hz)))]

end
end Tame.PL
end

/-! ## Intrexagon.Inward -/
section

/-!
# Small inward movements with the boundary away from a prescribed thin set
-/
namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {U V T H : Set Z} {u v : Z} {r : ℝ}

theorem safe_region (t : Graph.Thin T) (o : U ∈ 𝓝 u) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ closure V ⊆ U ∧ ∀ x ∈ T, x ∈ closure V → x ∈ V := by
  obtain ⟨A,B,a,b,d,m,n,p⟩ := t.separate (isClosed_singleton (x := u)) isOpen_interior.isClosed_compl
    (disjoint_singleton_left.mpr (not_not.mpr (mem_interior_iff_mem_nhds.mpr o)))
  have f := closure_minimal (show A ⊆ Bᶜ from fun _ w => disjoint_left.mp d w) b.isClosed_compl
  exact ⟨A,a,m (mem_singleton _),fun _ x => interior_subset (not_not.mp (fun e => f x (n e))),
    fun _ y x => (p y).resolve_right (f x)⟩

theorem direction (c : Convex ℝ H) (k : (interior H).Nonempty) (m : u ∈ H) :
    ∃ v, ‖v‖ < 1/2 ∧ u+v ∈ interior H := by
  have cl : u ∈ closure (interior H) := by
    rw [c.closure_interior_eq_closure_of_nonempty_interior k]
    exact subset_closure m
  obtain ⟨p,l,h⟩ := Metric.mem_closure_iff.mp cl _ (by norm_num : (0:ℝ) < 1/2)
  exact ⟨p-u,by rwa [← dist_eq_norm,dist_comm],by rwa [add_sub_cancel]⟩

theorem inward (o : IsOpen U) (v0 : ‖v‖ < 1/2) :
    ∃ G : Z ≃ₜ Z, PL.Made G ∧ (∀ x ∉ U, G x = x) ∧
      ∀ x ∈ U, G x = x + buffer Uᶜ x • v ∧ buffer Uᶜ x ∈ Ioc (0:ℝ) 1 := by
  have bd (x) : buffer Uᶜ x ∈ Icc (0:ℝ) 1 := ⟨buffer_nn _ _,buffer_le _ _⟩
  obtain ⟨G,a,e⟩ := PL.move_along (buffer_lip Uᶜ) zero_lt_one bd v (by linarith)
  refine ⟨G,a,fun x n => ?_,fun x h => ⟨by simpa using e x,?_,buffer_le _ _⟩⟩
  · simp [e,buffer_eq (show x ∈ Uᶜ from n)]
  apply buffer_pos
  rw [o.isClosed_compl.closure_eq]
  exact not_not.mpr h

theorem inward_hull (c : Convex ℝ H) (k : (interior H).Nonempty) (m : u ∈ H)
    (t : Graph.Thin T) (o : U ∈ 𝓝 u) :
    ∃ (G : Z ≃ₜ Z) (V : Set Z), PL.Made G ∧ IsOpen V ∧ u ∈ V ∧ closure V ⊆ U ∧
      (∀ x ∈ T, x ∈ closure V → x ∈ V) ∧ (∀ x ∉ V, G x = x) ∧
      ∀ x ∈ V, x ∈ H → G x ∈ interior H := by
  obtain ⟨v,l,i⟩ := direction c k m
  have y : ∀ᶠ x in 𝓝 u, x+v ∈ interior H :=
    (continuous_id.add continuous_const).continuousAt.eventually (isOpen_interior.mem_nhds i)
  obtain ⟨V,w,n,a,b⟩ := safe_region t (inter_mem o y)
  obtain ⟨G,g,r,h⟩ := inward w l
  refine ⟨G,V,g,w,n,fun _ z => (a z).1,b,r,?_⟩
  intro x p q
  obtain ⟨e,j⟩ := h x p
  have u := c.add_smul_sub_mem_interior q (show x+v ∈ interior H from (a (subset_closure p)).2) j
  rwa [add_sub_cancel_left,← e] at u

end
end Tame.Engulf
end

/-! ## Intrexagon.ClopenTargets -/
section

/-!
# Clopen patches covering a selected part of a compact fiber
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D : Set Z} {s t : ℝ}
  {u : Z} {x : Strip}
variable {B X : Set ℝ} {ι : Type} {W : ι → Set ℝ}

theorem refine_open (c : IsCompact X) (q : IsTotallyDisconnected X) (m : B ⊆ X)
    {U : B → Set ℝ} (o : ∀ x, IsOpen (U x)) (v : ∀ x : B, x.val ∈ U x) :
    ∃ ι : Type, Countable ι ∧ ∃ (W : ι → Set ℝ) (p : ι → B), PiecesOn B X W ∧
      ∀ i, W i ⊆ U (p i) := by
  let _ := totallyDisconnectedSpace_subtype_iff.mpr q
  apply groups c m U o
  intro x hx
  exact ⟨⟨x,hx⟩,by rw [connectedComponent_eq_singleton,singleton_subset_iff]; exact v _⟩

theorem PiecesOn.rooms [Countable ι] (a : PiecesOn B (visits f I u) W)
    (c : ContinuousOn f I) (j : InjOn f I) (cf : IsClosed F) (free : Free f I F u) :
    ∃ V : ι → Set ℝ, Pairwise (fun i k => Disjoint (V i) (V k)) ∧
      ∀ i, IsOpen (V i) ∧ (∀ s ∈ W i, (f s).1 ∈ V i) ∧
        (∀ s ∈ visits f I u, (f s).1 ∈ closure (V i) → s ∈ W i) ∧
        ∀ᶠ x in 𝓝 u, ∀ z ∈ V i, (z,x) ∉ F := by
  let H := fun s => (f s).1
  let L i := H '' W i
  let R i := H '' (visits f I u \ W i)
  have k (i) : IsCompact (L i) :=
    (a.comp i).image_of_continuousOn (c.fst.mono (fun _ m => (a.sub i m).1))
  have g (i) : IsCompact (R i) :=
    (a.comp' i).image_of_continuousOn (c.fst.mono (fun _ m => m.1.1))
  have clear (i) : L i ×ˢ {u} ⊆ Fᶜ := by
    rintro ⟨_,x⟩ ⟨⟨s,h,rfl⟩,m⟩
    have e := a.sub i h
    exact (show f s = (H s,x) from Prod.ext rfl (e.2.trans (show x = u from m).symm)) ▸ free _ e
  choose V D op d v b x using fun i =>
    generalized_tube_lemma (k i) isCompact_singleton cf.isOpen_compl (clear i)
  have sub (i) : L i ⊆ V i ∩ (R i)ᶜ := by
    refine fun _ h => ⟨v i h,?_⟩
    rintro ⟨t,⟨m,n⟩,y⟩
    obtain ⟨s,z,rfl⟩ := h
    have e := a.sub i z
    exact n ((j m.1 e.1 (Prod.ext y (m.2.trans e.2.symm))).symm ▸ z)
  have sep (i k) (n : i ≠ k) : Disjoint (L i) (V k ∩ (R k)ᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,m,rfl⟩ y
    exact y.2 ⟨s,⟨a.sub i m,disjoint_left.mp (a.dis n) m⟩,rfl⟩
  obtain ⟨U,y,l⟩ := open_parts (fun i => (k i).isClosed)
    (fun i => (op i).inter (g i).isClosed.isOpen_compl) sub sep
  refine ⟨U,l,fun i => ⟨(y i).1,fun _ m => (y i).2.1 (mem_image_of_mem _ m),?_,?_⟩⟩
  · intro s m e
    exact by_contra fun z => ((y i).2.2 e).2 ⟨s,⟨m,z⟩,rfl⟩
  filter_upwards [(d i).mem_nhds (b i (mem_singleton u))] with q h z m
  exact x i (show (z,q) ∈ V i ×ˢ D i from ⟨((y i).2.2 (subset_closure m)).1,h⟩)

structure WindowAt (f : ℝ → Strip) (I L W : Set ℝ) (u : Z) (V : Set ℝ)
    (p : ℝ → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  cont : Continuous p
  bound : ∀ x, p x ∈ Icc (0:ℝ) 1
  off : ∀ z ∉ V, p z = 0
  marked : ∀ s ∈ W, (f s).1 ∈ V
  band : ∀ s ∈ I, (f s).2 ∈ ball u ρ → (f s).1 ∈ closure V →
    s ∈ L ∧ (f s).1 ∈ V ∧ ∀ᶠ t in 𝓝[I] s, p (f t).1 = 1

theorem durable {H : ℝ → Prop} (m : ∀ᶠ t in 𝓝[I] s, H t) :
    ∀ᶠ x in 𝓝 s, ∀ᶠ t in 𝓝[I] x, H t :=
  (eventually_nhdsWithin_iff.mp m).eventually_nhds.mono fun _ h => eventually_nhdsWithin_iff.mpr h

theorem band_window {V L A : Set ℝ} (c : ContinuousOn f I) (k : IsCompact I)
    (b : IsCompact A) (h : A ⊆ visits f I u) (l : ∀ s ∈ A, L ∈ 𝓝[I] s)
    (op : IsOpen V) (v : ∀ s ∈ A, (f s).1 ∈ V)
    (y : ∀ s ∈ visits f I u, (f s).1 ∈ closure V → s ∈ A) :
    ∃ p ρ, WindowAt f I L A u V p ρ := by
  let H := (fun s => (f s).1) '' A
  have cl : IsClosed H := (b.image_of_continuousOn (c.fst.mono (fun _ w => (h w).1))).isClosed
  have d : H ⊆ V := image_subset_iff.mpr fun _ z => v _ z
  obtain ⟨p,r,w,e,g⟩ := plateau cl op d
  let P s := (f s).1 ∈ closure V → s ∈ L ∧ (f s).1 ∈ V ∧ ∀ᶠ t in 𝓝[I] s, p (f t).1 = 1
  have near (s) (m : s ∈ I) (x : (f s).2 = u) : ∀ᶠ j in 𝓝[I] s, P j := by
    by_cases a : (f s).1 ∈ closure V
    · have ms := y s ⟨m,x⟩ a
      have sp : ∀ᶠ t in 𝓝[I] s, p (f t).1 = 1 := (c.fst s m).eventually (g _ (mem_image_of_mem _ ms))
      filter_upwards [l s ms,(c.fst s m).eventually (op.mem_nhds (v _ ms)),
        (durable sp).filter_mono nhdsWithin_le_nhds] with t a b z using fun _ => ⟨a,b,z⟩
    filter_upwards [(c.fst s m).eventually (isClosed_closure.isOpen_compl.mem_nhds a)] with t h using
      fun z => (h z).elim
  obtain ⟨ρ,z,j⟩ := Tip.localize k c.snd near
  exact ⟨p,ρ,z,r,w,e,v,fun _ n y => j _ n y⟩

end
end Tame.Clear
end

end
