module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.Foundations
public import Intrexagon.LocalGeometry
public import Intrexagon.TrefoilGeometry
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.Topology.Part05

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.TubeGluing -/
section

/-! # A single product chart on the union of the closed balls -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S : Set Space} {a b v t l r : ℝ}
  {I O L R P : Set Sphere} {M : Set R3} {d e f : Plane → R3}
open Tame.Cut
open Poly Square
variable {F G₀ : R3 → Sphere} {f : R3 → R3} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}

theorem bottom_mem (m : z ∈ slab) : ((-1,z) : R3) ∈ cube := by
  rw [cube_iff,Prod.norm_mk,Real.norm_eq_abs,abs_neg,abs_one,max_eq_left m]

theorem box_ends (m : x ∈ box) (i : x.1 = 1 ∨ x.1 = -1) :
    ∃ y ∈ slab, x = (1,y) ∨ x = (-1,y) :=
  ⟨_,(box_iff.mp m).2,i.imp (fun e => Prod.ext e rfl) (fun e => Prod.ext e rfl)⟩

structure Solid (H : Space ≃ₜ R3) (R : Domain → Sphere) (L O : Set Sphere)
    (d e : Plane → R3) (s : ℝ) : Prop where
  fit : Fit R Tube (closure L ∪ closure O)
  parts : Twins H (R ∘ east) (R ∘ west) L O d e s

theorem Twins.congr (q : Twins H F G₀ L O d e s)
    (i : EqOn (R ∘ east) F box) (j : EqOn (R ∘ west) G₀ box) : Solid H R L O d e s := by
  have step {J K : R3 → Sphere} {V : Set Sphere} (p : Fill H J V) (a : EqOn K J box) :
      Fill H K V := by
    obtain ⟨f,k,b⟩ := p.formulas
    exact ⟨p.full.congr a.symm,p.inside.congr (a.symm.mono ball_subset_closedBall),
      f,k,(a.mono cube_box).trans b⟩
  have t : Twins H (R ∘ east) (R ∘ west) L O d e s :=
    ⟨q.sign,step q.first i,step q.second j,
      fun z m => ⟨(i (cube_box (top_mem m))).trans (q.start z m).1,
        (j (cube_box (top_mem m))).trans (q.start z m).2⟩,
      fun z m => ⟨(i (cube_box (bottom_mem m))).trans (q.finish z m).1,
        (j (cube_box (bottom_mem m))).trans (q.finish z m).2⟩,q.meet⟩
  refine ⟨?_,t⟩
  have k := isCompact_closedBall (0:R3) 1
  have a : Fit R (east '' box) (closure L) :=
    (t.first.full.comp (east_fit.inverse k)).congr (by
      rintro _ ⟨x,m,rfl⟩
      simp only [comp_apply,east_fit.left m])
  have b : Fit R (west '' box) (closure O) :=
    (t.second.full.comp (west_fit.inverse k)).congr (by
      rintro _ ⟨x,m,rfl⟩
      simp only [comp_apply,west_fit.left m])
  rw [tube_eq]
  apply a.union b (k.image east_cont).isClosed (k.image west_cont).isClosed
  rw [t.meet]
  have end_pt {x : R3} (p : x ∈ cube) (l : |x.1| = 1) :
      east x ∈ (east '' box) ∩ (west '' box) :=
    ⟨mem_image_of_mem _ (cube_box p),⟨x,cube_box p,(shared l x.2).symm⟩⟩
  rintro x (⟨_,⟨z,v,rfl⟩,rfl⟩|⟨_,⟨z,v,rfl⟩,rfl⟩)
  · exact ⟨_,end_pt (top_mem v) abs_one,(t.start z v).1⟩
  have h : mirror s z ∈ slab := (mirror_norm t.sign z).trans_le v
  exact ⟨_,end_pt (bottom_mem h) (by norm_num),by
    simpa only [comp_apply,mirror_eq t.sign] using (t.finish _ h).1⟩

theorem Trim.solid (q : Trim K H S I O L P a b d e M) :
    ∃ R s, Solid H R L O d e s := by
  classical
  obtain ⟨F,G,s,p⟩ := q.twins
  let R (x : Domain) := if x ∈ east '' box then F (invFunOn east box x)
    else G (invFunOn west box x)
  have i : EqOn (R ∘ east) F box := by
    intro x m
    simp only [comp_apply,R,ite_eq_left (mem_image_of_mem east m),east_fit.left m]
  refine ⟨R,s,p.congr i ?_⟩
  intro y n
  by_cases t : west y ∈ east '' box
  · obtain ⟨x,m,e⟩ := t
    obtain ⟨rfl,l⟩ := ends_only m n e
    change R (west x) = _
    rw [← e,show R (east x) = F x from i m]
    obtain ⟨z,r,rfl|rfl⟩ := box_ends m l
    · exact (p.start z r).1.trans (p.start z r).2.symm
    exact (p.finish z r).1.trans (p.finish z r).2.symm
  simp only [comp_apply,R,ite_eq_right t,west_fit.left n]

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeWinding -/
section

/-! # A lift through the two product charts -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O L R P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {f g : R3 → R3} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}

def rate (x : R3) : R3 := ((1-x.1)/4,x.2)
def back (x : R3) : R3 := ((3+x.1)/4,x.2)

structure Reads (K : Knot) (R : Domain → Sphere) (w : ℝ → R3) : Prop where
  cont : Continuous w
  shift : ∀ t (n : ℤ), w (t+n) = ((w t).1 + n,(w t).2)
  bound : ∀ t, ‖(w t).2‖ < 1
  reads : ∀ t, R (Turn.wrap (w t)) = onK K t

theorem reads_period {v : ℝ → R3} (c : ContinuousOn v (Icc a (a+1)))
    (e : v (a+1) = ((v a).1+1,(v a).2))
    (b : ∀ x ∈ Icc a (a+1), ‖(v x).2‖ < 1)
    (h : ∀ x ∈ Icc a (a+1), R (Turn.wrap (v x)) = onK K x) :
    ∃ w, Reads K R w := by
  let d (x : ℝ) : R3 := ((v x).1-x,(v x).2)
  have t : d a = d (a+1) := by unfold d; rw [e]; ext <;> dsimp <;> ring
  have p : ContinuousOn d (Icc a (a+1)) := (c.fst.sub continuousOn_id).prodMk c.snd
  let g := AddCircle.liftIco (1:ℝ) a d ∘ modOne
  have j : Continuous g := (AddCircle.liftIco_continuous t p).comp modOne_cont
  let w (x : ℝ) : R3 := ((g x).1+x,(g x).2)
  have l (x : ℝ) (m : x ∈ Ico a (a+1)) : w x = v x := by
    have y : g x = d x := AddCircle.liftIco_coe_apply m
    simp [w,y,d]
  have q (x : ℝ) (n : ℤ) : w (x+n) = ((w x).1+n,(w x).2) := by
    have y : g (x+n) = g x := by simp [g,modOne_add]
    simp [w,y,add_assoc]
  have z (x : ℝ) : ‖(w x).2‖ < 1 ∧ R (Turn.wrap (w x)) = onK K x := by
    obtain ⟨n,m,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ) < 1) x a
    have f : onK K (x-n • (1:ℝ)) = onK K x := (show Periodic (onK K) 1 from period K).sub_zsmul_eq n
    simp only [zsmul_eq_mul,mul_one] at m f
    have k := h _ (Ico_subset_Icc_self m)
    have u := b _ (Ico_subset_Icc_self m)
    rw [← l _ m,f] at k
    rw [← l _ m] at u
    have y : w x = ((w (x-n)).1+n,(w (x-n)).2) := by simpa using q (x-n) n
    rw [y]
    exact ⟨u,by simp only [Turn.wrap,Prod.map_apply,id_eq,modOne_add,modOne_integer,add_zero]; exact k⟩
  exact ⟨w,⟨(j.fst.add continuous_id).prodMk j.snd,q,fun x => (z x).1,fun x => (z x).2⟩⟩

theorem in_core {U : Set Sphere} {t : ℝ} (p : Fill H F U) (m : onK K t ∈ U) :
    invFunOn F box (onK K t) ∈ Banks.core := by
  obtain ⟨x,h,i⟩ := p.inside.onto m
  rw [← i,p.full.left (ball_subset_closedBall h)]
  exact h

theorem Trim.endpoints (q : Trim K H S I O L P a b d e M) (p : Solid H R L O d e s) :
    ∃ z ∈ Poly.inner, ∃ w ∈ Poly.inner,
      (R ∘ east) (1,z) = onK K a ∧ (R ∘ west) (1,z) = onK K a ∧
      (R ∘ east) (-1,w) = onK K b ∧ (R ∘ west) (-1,w) = onK K b := by
  obtain ⟨z,m,l⟩ := q.cut.start
  obtain ⟨y,n,r⟩ := q.cut.finish
  have j : mirror s y ∈ Poly.inner := inner_iff.mpr
    ((mirror_norm p.parts.sign _).trans_lt (inner_iff.mp n))
  have i := p.parts.start z (inner_slab m)
  have k := p.parts.finish _ (inner_slab j)
  rw [l,place_apply] at i
  rw [mirror_eq p.parts.sign,r,place_apply] at k
  exact ⟨z,m,_,j,i.1,i.2,k⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeReads -/
section

/-! # The two arcs wind around the product exactly once -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O A B L R P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {f g : R3 → R3} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {R : Domain → Sphere}

theorem Trim.winding (q : Trim K H S I O L P a b d e M) (p : Solid H R L O d e s) :
    ∃ w, Reads K R w := by
  obtain ⟨x,m,y,n,l,r,g,h⟩ := q.endpoints p
  let F := R ∘ east
  let G := R ∘ west
  let f := invFunOn F box ∘ onK K
  let k := invFunOn G box ∘ onK K
  have A : Fit F box (closure L) := p.parts.first.full
  have B : Fit G box (closure O) := p.parts.second.full
  have ca := q.small.closed_arc
  have cb := q.old.swap.closed_arc
  have a₀ : f a = (1,x) := by
    unfold f
    rw [comp_apply,← l]
    exact A.left (cube_box (top_mem (inner_slab m)))
  have a₁ : f b = (-1,y) := by
    unfold f
    rw [comp_apply,← g]
    exact A.left (cube_box (bottom_mem (inner_slab n)))
  have b₀ : k b = (-1,y) := by
    unfold k
    rw [comp_apply,← h]
    exact B.left (cube_box (bottom_mem (inner_slab n)))
  have b₁ : k (a+1) = (1,x) := by
    unfold k
    rw [comp_apply,period,← r]
    exact B.left (cube_box (top_mem (inner_slab m)))
  let v (t : ℝ) := if t ≤ b then rate (f t) else back (k t)
  have av : EqOn v (rate ∘ f) (Icc a b) := fun _ u => ite_eq_left u.2
  have bv : EqOn v (back ∘ k) (Icc b (a+1)) := by
    intro t i
    rcases i.1.eq_or_lt with e|e
    · rw [← e]
      norm_num [v,a₁,b₀,rate,back]
    exact ite_eq_right e.not_ge
  have ka := isCompact_closedBall (0:R3) 1
  have af : ContinuousOn f (Icc a b) :=
    (A.inverse ka).cont.comp (onK_cont K).continuousOn ca
  have bf : ContinuousOn k (Icc b (a+1)) :=
    (B.inverse ka).cont.comp (onK_cont K).continuousOn cb
  have u := Icc_union_Icc_eq_Icc q.old.lt.le q.old.short.le
  have c : ContinuousOn v (Icc a (a+1)) := by
    rw [← u]
    have t : Continuous rate := by unfold rate; fun_prop
    have w : Continuous back := by unfold back; fun_prop
    exact ((t.comp_continuousOn af).congr av).union_of_isClosed
      ((w.comp_continuousOn bf).congr bv) isClosed_Icc isClosed_Icc
  apply reads_period (R := R) c
  · rw [av (left_mem_Icc.mpr q.old.lt.le),bv (right_mem_Icc.mpr q.old.short.le)]
    norm_num [a₀,b₁,back,rate]
  · intro t i
    rw [← u] at i
    rcases i with j|j
    · rw [av j]
      change ‖(f t).2‖ < 1
      rcases j.1.eq_or_lt with e|e
      · rw [← e,a₀]; exact inner_iff.mp m
      rcases j.2.eq_or_lt with w|w
      · rw [w,a₁]; exact inner_iff.mp n
      exact inner_iff.mp (core_iff.mp
        (in_core p.parts.first (q.small.arc (show t ∈ Ioo a b from ⟨e,w⟩)))).2
    rw [bv j]
    change ‖(k t).2‖ < 1
    rcases j.1.eq_or_lt with e|e
    · rw [← e,b₀]; exact inner_iff.mp n
    rcases j.2.eq_or_lt with w|w
    · rw [w,b₁]; exact inner_iff.mp m
    exact inner_iff.mp (core_iff.mp
      (in_core p.parts.second (q.old.rest (show t ∈ Ioo b (a+1) from ⟨e,w⟩)))).2
  intro t i
  rw [← u] at i
  rcases i with j|j
  · rw [av j]
    exact A.right (ca j)
  rw [bv j]
  exact B.right (cb j)

end
end Tame.Subdivision
end

/-! ## Intrexagon.ShaveWeight -/
section

/-! # A continuous PL height vanishing on prescribed disks -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U V D : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

theorem Weight.join (p : Weight S U f) (q : Weight S V g) :
    Weight S (U ∪ V) (fun x => min (f x) (g x)) := by
  refine ⟨by have a := p.cont; have b := q.cont; fun_prop,p.pl.mn q.pl,fun x m => le_min (p.nn x m) (q.nn x m),?_⟩
  intro x m
  rw [mem_union,← p.zero x m,← q.zero x m]
  simp only [le_antisymm_iff,min_le_iff,le_min_iff,p.nn x m,q.nn x m,and_true]

theorem face_weight (q : Disk e) (j : panel e ⊆ S) (closed : IsClosed (S \ face e)) :
    ∃ g, Weight S (S \ face e) g := by
  classical
  let h := invFunOn e slab
  have a : Fit e slab (panel e) := Fit.inclusion q.cont q.inj
  have c : ContinuousOn h (panel e) := (a.inverse slab_compact).cont
  have l : Form (panel e) h := inverse_map q.inverse (fun _ m => a.left m)
  let g (x) := if x ∈ panel e then 1-‖h x‖ else 0
  have m : EqOn g (fun x => 1-‖h x‖) (panel e) := fun _ n => ite_eq_left n
  have v : EqOn g (fun _ => 0) (S \ face e) := by
    intro x i
    by_cases t : x ∈ panel e
    · obtain ⟨u,rfl⟩ := ((Disk.split e).subset t).resolve_left i.2
      rw [m t]
      change 1 - ‖h (e (rim u))‖ = 0
      rw [show h (e (rim u)) = rim u from a.left (rim_norm _).le,rim_norm,sub_self]
    exact ite_eq_right t
  have k := union_sdiff_cancel' (face_sub e) j
  have u : ContinuousOn g (panel e) := (continuousOn_const.sub c.norm).congr m
  have z : ContinuousOn g (S \ face e) := continuousOn_const.congr v
  refine ⟨g,⟨?_,?_,?_,?_⟩⟩
  · exact k ▸ u.union_of_isClosed z q.compact.isClosed closed
  · exact k ▸ (((Writes.const _ id 1).sub l.norm2).congr m.symm).join
      ((Writes.const _ id 0).congr v.symm)
  · intro x i
    by_cases n : x ∈ panel e
    · rw [m n]
      exact sub_nonneg.mpr ((a.inverse slab_compact).maps n)
    rw [v ⟨i,fun t => n (face_sub e t)⟩]
  intro x i
  refine ⟨fun t => ⟨i,?_⟩,fun n => v n⟩
  rintro ⟨y,b,rfl⟩
  simp only [m (a.maps (inner_slab b)),show h (e y) = y from a.left (inner_slab b)] at t
  exact (sub_pos.mpr (inner_iff.mp b)).ne' t

theorem weight (p : Round S) (q : Disk d) (s : panel d ⊆ S) :
    ∃ f, Weight S (panel d) f := by
  obtain ⟨e,h,z⟩ := p.other q s
  have t : Divide S d e := ⟨h,z⟩
  have eq : S \ face e = panel d :=
    Subset.antisymm (fun _ u => by_contra fun n => u.2 (t.symm.out u.1 n))
      (fun _ u => ⟨s u,disjoint_right.mp t.symm.miss u⟩)
  rw [← eq]
  exact face_weight h.b t.right (by rw [eq]; exact q.compact.isClosed)

end
end Tame.Cut
end

/-! ## Intrexagon.ShaveSurface -/
section

/-! # Moving a whole sphere inward except for its end disks -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U V D K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

theorem shrink_caps (p : Round S) (s : ∀ x, Signed S f x)
    (i : Disk d) (j : Disk e) (l : panel d ⊆ S) (r : panel e ⊆ S)
    (o : IsOpen U) (u : S ⊆ U) (z : IsClosed K) (k : S ∩ K ⊆ face d ∪ face e) :
    ∃ G : R3 ≃ₜ R3, PL.Both G ∧ G '' S ⊆ U ∧ EqOn G id (panel d ∪ panel e) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, G y = y) ∧ ∀ y ∈ G '' S, y ∈ panel d ∪ panel e ∨ 0 < f y := by
  obtain ⟨h,w⟩ := weight p i l
  obtain ⟨j₀,v⟩ := weight p j r
  obtain ⟨d',a,b⟩ := p.other i l
  obtain ⟨e',c,t⟩ := p.other j r
  have B : Divide S d d' := ⟨a,b⟩
  have C : Divide S e e' := ⟨c,t⟩
  have comp := a.b.compact.inter c.b.compact
  have sub : panel d' ∩ panel e' ⊆ S := inter_subset_left.trans B.right
  have m : panel d' ∩ panel e' ⊆ U ∩ Kᶜ := by
    rintro x n
    exact ⟨u (sub n),fun h => (k ⟨sub n,h⟩).elim
      (fun q => disjoint_left.mp B.miss q n.1) (fun q => disjoint_left.mp C.miss q n.2)⟩
  obtain ⟨V,op,y,q⟩ := normal_exists_closure_subset comp.isClosed (o.inter z.isOpen_compl) m
  obtain ⟨G,a₁,b₁,c₁⟩ := (w.join v).raise_set (union_subset l r) p s comp sub op y
  refine ⟨G,a₁.pl,support_image a₁.off u ((subset_closure.trans q).trans inter_subset_left),b₁,
    fun x m => eq_off a₁.off (fun i => (q i).2 m),?_⟩
  rintro _ ⟨x,i,rfl⟩
  by_cases n : x ∈ panel d ∪ panel e
  · exact Or.inl ((show G x = x from b₁ n).symm ▸ n)
  exact Or.inr (c₁ _ ⟨(B.union.subset i).resolve_left (fun t => n (Or.inl t)),
    (C.union.subset i).resolve_left (fun t => n (Or.inr t))⟩ n)

end
end Tame.Cut
end

/-! ## Intrexagon.ShaveTrim -/
section

/-! # Exact prescription of the two end disks of a sleeve -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M N : Set R3} {d e g : Plane → R3}
open Tame.Cut
open Poly Square
variable {g : R3 → R3} {x y : R3}

theorem cap_new {V X : Set R3} {h k : Plane → R3} (p : Round V)
    (a : Disk h) (b : Disk k) (c : Disjoint (panel h) (panel k))
    (i : panel h ⊆ V) (j : panel k ⊆ V)
    (w : ∀ y ∈ V ∩ X, y ∈ panel h ∪ panel k) :
    ∃ M, Capped V M h k ∧ IsClosed M ∧ M ∩ X ⊆ seam h ∪ seam k := by
  obtain ⟨d,g,m⟩ := p.other a i
  obtain ⟨e,t,n⟩ := p.other b j
  have q := (show Ends V h d k e from ⟨⟨g,m⟩,⟨t,n⟩,c⟩).capped
  refine ⟨_,q,g.b.compact.isClosed.inter t.b.compact.isClosed,?_⟩
  rintro y ⟨s,x⟩
  exact (w _ ⟨q.wall s,x⟩).imp (fun h => q.front.subset ⟨h,s⟩)
    (fun k => q.rear.subset ⟨k,s⟩)

theorem Trim.prescribe {h k : Plane → R3} (q : Trim K H S I O L P a b d e M)
    (o : IsOpen U) (u : shell d e M ⊆ H '' U) (i : Disk h) (j : Disk k)
    (ha : H (K.curve a) ∈ face h) (kb : H (K.curve b) ∈ face k)
    (l : panel h ⊆ panel d) (r : panel k ⊆ panel e) :
    ∃ L' P' M', Trim K H S I O L' P' a b h k M' ∧ shell h k M' ⊆ H '' U := by
  let V := shell d e M
  let X := H '' (OnePoint.some ⁻¹' closure O)
  have sub : panel h ⊆ V := l.trans q.cut.new.sub
  have sub' : panel k ⊆ V := r.trans q.cut.new.swap.sub
  have t : V ∩ H '' range K.curve ⊆ face h ∪ face k := by
    rintro y ⟨m,n⟩
    rcases q.cut.through.only _ m n with v|v
    · exact Or.inl (v.symm ▸ ha)
    exact Or.inr (v.symm ▸ kb)
  have s := q.small.split
  rw [reduced,placed] at s
  obtain ⟨φ,sg,_,right⟩ := s.sign
  have w : ∀ x, Sides.Signed V (φ ∘ place H) x := by
    have v := open_sign (place_open H) sg
    rwa [(place_inj H).preimage_image] at v
  obtain ⟨G,b₁,t₁,eq,off,pos⟩ := shrink_caps q.cut.new.round w i j sub sub'
    (H.isOpenMap _ o) u ((Ray.knot_compact K).image H.continuous).isClosed t
  have thru := q.cut.through.preserve b₁ off
  have x (y) (m : y ∈ G '' V ∩ X) : y ∈ panel h ∪ panel k := by
    apply (pos _ m.1).resolve_right
    have c : place H y ∈ closure O := by
      obtain ⟨z,n,e⟩ := m.2
      rw [← e,place_apply]
      exact n
    rcases s.right.edge.subset (closure_mono q.guard c) with v|v
    · simp [right _ v]
    simp [((sg _).1 v).1]
  have keep : panel h ∪ panel k ⊆ G '' V := fun y m =>
    ⟨y,union_subset sub sub' m,eq m⟩
  obtain ⟨N,z,closed,rim⟩ := cap_new thru.round i j (q.cut.new.sep.mono l r)
    (subset_union_left.trans keep) (subset_union_right.trans keep) x
  have free : Disjoint N (H '' range K.curve) := by
    refine disjoint_left.mpr fun y m n => ?_
    rcases thru.only _ (z.wall m) n with h|h
    · exact disjoint_right.mp z.miss m (h.symm ▸ ha)
    exact disjoint_right.mp z.swap.miss m (h.symm ▸ kb)
  have v : G '' V = shell h k N := z.union
  rw [v] at z t₁
  have sl : Sleeve (H '' range K.curve) (H '' S) X (H (K.curve a)) (H (K.curve b)) h k N :=
    ⟨q.cut.old,q.cut.side,l.trans q.cut.front,r.trans q.cut.back,ha,kb,closed,z,rim,free⟩
  obtain ⟨L',P',p⟩ := placed_cell q.old.made sl.through q.old.lt q.old.short
  exact ⟨_,_,_,⟨q.old,sl,p⟩,t₁⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionFence -/
section

/-! # Changes of chart preserving all earlier cuts
A closed set with finitely many intersections with the knot can be
fixed while finding the next cutting disk or a new sleeve. -/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T U D W : Set Space} {a b u v t l r : ℝ}
variable {O V X Y Z : Set Space} {d e f g : Plane → R3}

structure Fence (K : Knot) (W : Set Space) : Prop where
  closed : IsClosed W
  finite : (W ∩ range K.curve).Finite

theorem Fence.join (p : Fence K S) (q : Fence K W) : Fence K (S ∪ W) :=
  ⟨p.closed.union q.closed,by rw [union_inter_distrib_right]; exact p.finite.union q.finite⟩

theorem Fence.missing (p : Fence K S) (l r : ℝ) :
    (K.curve '' Icc l r \ Sᶜ).Finite := by
  apply p.finite.subset
  rintro _ ⟨⟨t,_,rfl⟩,n⟩
  exact ⟨not_not.mp n,mem_range_self _⟩

theorem links_fence (p : Links K H S a b) : Fence K S := by
  refine ⟨(Links.compact p).isClosed,?_⟩
  apply ((finite_singleton (K.curve b)).insert (K.curve a)).subset
  exact fun _ m => Links.hit p m.1 m.2

theorem dividing_fixed (z : Fence K W) (p : ∀ t, BoxAt K t) (h : PL.Made H) (s : Links K H S a b)
    (i : a < l) (j : l < r) (k : r < b) (m : b < a+1) :
    ∃ v ∈ Ioo l r, ∃ (J : Space ≃ₜ R3) (A B D : Plane → R3), PL.Made J ∧ EqOn J H S ∧ EqOn J H W ∧
      Slice (J '' range K.curve) (J '' S) (J (K.curve a)) (J (K.curve b)) (J (K.curve v)) A B D := by
  obtain ⟨t,h0,h1⟩ := exists_between (sub_lt_iff_lt_add.mpr m)
  obtain ⟨u,hu,v,hv,J,T,hj,eq,_,g⟩ := following p h h1 i.le j (k.trans (sub_lt_iff_lt_add.mp h0)) isOpen_univ
    (subset_univ _) ((links_fence s).join z).closed.isOpen_compl (((links_fence s).join z).missing t r)
  rw [compl_compl] at eq
  have protect := eq.mono (show W ⊆ S ∪ W from subset_union_right)
  have eq := eq.mono (show S ⊆ S ∪ W from subset_union_left)
  have w := Links.agree s eq
  have va := i.trans hv.1
  have vb := hv.2.trans k
  have bu : b < u+1 := sub_lt_iff_lt_add.mp (h0.trans hu.1)
  have g' : Links K J T v (u+1) := by unfold Links; rw [K.periodic]; exact Through.symm g
  obtain ⟨dis,F,d,ne⟩ := Links.interlace w g' va vb bu (add_lt_add_left hu.2 1)
  rw [K.periodic] at ne
  obtain ⟨A,B,D,z⟩ := slice (cyclic K J) ((Ray.knot_compact K).image J.continuous).isClosed w g dis ⟨F,d,ne.symm⟩
  exact ⟨v,hv,J,A,B,D,hj,eq,protect,z⟩

/-- The two end disks may be required to lie in arbitrary neighborhoods
of the two original marks. The wall stays on the side of the chosen arc. -/
theorem Sector.sleeve_fixed (z : Fence K D) (s : Sector K H S O a b) (p : ∀ t, BoxAt K t)
    (o : IsOpen V) (m : K.curve '' Icc a b ⊆ V)
    (x : X ∈ 𝓝 (K.curve a)) (y : Y ∈ 𝓝 (K.curve b)) :
    ∃ (J : Space ≃ₜ R3), ∃ d f W, PL.Made J ∧ EqOn J H S ∧ EqOn J H D ∧
      Sleeve (J '' range K.curve) (J '' S) (J '' O) (J (K.curve a)) (J (K.curve b)) d f W ∧
      panel d ⊆ J '' X ∧ panel f ⊆ J '' Y ∧ shell d f W ⊆ J '' V := by
  obtain ⟨L,R,i,j,k,l,n⟩ := t2_separation (Ray.knot_distinct K s.lt s.short)
  let A := L ∩ interior X
  let B := R ∩ interior Y
  let Z := V ∩ (Oᶜ ∪ (A ∪ B))
  have t : IsOpen A := i.inter isOpen_interior
  have u : IsOpen B := j.inter isOpen_interior
  have w : IsOpen Z := o.inter (s.closed.isOpen_compl.union (t.union u))
  have r : K.curve a ∈ A := ⟨k,mem_interior_iff_mem_nhds.mpr x⟩
  have q : K.curve b ∈ B := ⟨l,mem_interior_iff_mem_nhds.mpr y⟩
  have h : K.curve '' Icc a b ⊆ Z := by
    rintro _ ⟨z,d,rfl⟩
    refine ⟨m ⟨_,d,rfl⟩,?_⟩
    rcases d.1.eq_or_lt with e|e
    · rw [← e]; exact Or.inr (Or.inl r)
    rcases d.2.eq_or_lt with f|f
    · rw [f]; exact Or.inr (Or.inr q)
    exact Or.inl (s.inside (show z ∈ Ioo a b from ⟨e,f⟩))
  have dis : Disjoint A B := n.mono inter_subset_left inter_subset_left
  have cover : Z ∩ O ⊆ A ∪ B := fun _ h => h.1.2.resolve_left (fun a => a h.2)
  obtain ⟨U,d,e,f,g,op,sub,arc,P,Q,ports⟩ := s.ports t u dis cover w h r q
  -- Place the two new passages just outside the given arc, in the
  -- same two neighborhoods used to choose the ports.
  obtain ⟨l,la,xi⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (K.continuous.continuousAt (t.mem_nhds r)))
  obtain ⟨r,br,yi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (K.continuous.continuousAt (u.mem_nhds q)))
  obtain ⟨L,left,l0⟩ := exists_between (max_lt la (sub_lt_iff_lt_add.mpr s.short))
  have bl : b < L+1 := sub_lt_iff_lt_add.mp ((max_lt_iff.mp left).2)
  obtain ⟨R,r0,k⟩ := exists_between (lt_min br bl)
  have fence := (links_fence s.link).join z
  obtain ⟨m,⟨lm,ma⟩,n,⟨bn,nr⟩,J,T,made,eq,into,link⟩ := following p s.made l0 s.lt.le r0
    (lt_min_iff.mp k).2 op arc fence.closed.isOpen_compl (fence.missing _ _)
  rw [compl_compl] at eq
  have fix := eq.mono (show S ⊆ S ∪ D from subset_union_left)
  have off {t : ℝ} (l : b < t) (r : t < a+1) : K.curve t ∈ O ∧ K.curve t ∉ S :=
    ⟨s.outside (show t ∈ Icc b (a+1) from ⟨l.le,r.le⟩),
      Links.avoid s.link (s.lt.trans l) r l.ne' s.lt s.short⟩
  have qm := off (bl.trans (add_lt_add_left lm 1)) (add_lt_add_left ma 1)
  have qn := off bn (nr.trans ((lt_min_iff.mp k).2.trans (add_lt_add_left l0 1)))
  rw [K.periodic m] at qm
  have miss := link.missing (mt J.injective.mem_set_image.mp qm.2) (mt J.injective.mem_set_image.mp qn.2)
  rw [inter_comm] at miss
  have meet : J '' S ∩ J '' U ⊆ face d ∪ face f := by
    rw [← image_inter J.injective,(fix.mono inter_subset_left).image_eq,image_inter H.injective]
    exact ports
  obtain ⟨d',f',W,wall,first,last,small⟩ := (s.windows J t u dis cover).build (cyclic K J)
    ((Ray.knot_compact K).image J.continuous).isClosed (Links.agree s.link fix) link miss
    (J.isOpenMap _ op) (image_mono into) (J.isOpenMap _ w) (image_mono sub)
    (Port.rechart P s.link fix) (Port.rechart Q (Through.symm s.link) fix) meet
    ⟨mem_image_of_mem J (xi ⟨(max_lt_iff.mp left).1.trans lm,ma⟩),mem_image_of_mem J qm.1⟩
    ⟨mem_image_of_mem J (yi ⟨bn,nr.trans (lt_min_iff.mp k).1⟩),mem_image_of_mem J qn.1⟩
  exact ⟨J,d',f',W,made,fix,eq.mono subset_union_right,wall,
    first.trans (image_mono (inter_subset_right.trans interior_subset)),
    last.trans (image_mono (inter_subset_right.trans interior_subset)),small.trans (image_mono inter_subset_left)⟩

end
end Tame.View
end

/-! ## Intrexagon.SubdivisionChange -/
section

/-! # Retaining a trimming after changing coordinates -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S U W : Set Space} {a b u v t l r : ℝ}
  {I O L R P Q : Set Sphere} {M : Set R3} {d e f : Plane → R3}
open Tame.Cut
open Poly
variable {h k i j : Plane → R3} {x : R3}
attribute [local instance] Double.metric

theorem pre_eq (u : EqOn J H (H ⁻¹' M)) : J ⁻¹' M = H ⁻¹' M := by
  have j := u.image_eq
  rw [image_preimage_eq _ H.surjective] at j
  exact (congrArg (fun U => J ⁻¹' U) j.symm).trans (J.injective.preimage_image _)

theorem symm_eq (u : EqOn J H (H ⁻¹' M)) : EqOn J.symm H.symm M :=
  fun x m => J.symm_apply_eq.mpr ((u (show H.symm x ∈ H ⁻¹' M by simpa)).trans
    (H.apply_symm_apply x)).symm

theorem Trim.rechart (q : Trim K H S I O L P a b d e M) (h : PL.Made J)
    (p : EqOn J H S) (u : EqOn J H (reduced H d e M)) :
    Trim K J S I O L P a b d e M := by
  have old := q.old.rechart h p
  have sm := q.small.rechart h u
  have eq : reduced J d e M = reduced H d e M := pre_eq u
  rw [← eq] at sm
  have through := sm.links
  rw [Links,reduced,image_preimage_eq _ J.surjective] at through
  refine ⟨old,⟨old.links,old.sector.side J,?_,?_,?_,?_,q.cut.closed,q.cut.new,?_,?_⟩,sm⟩
  · rw [p.image_eq]; exact q.cut.front
  · rw [p.image_eq]; exact q.cut.back
  · rw [p (Links.first q.old.links)]; exact q.cut.start
  · rw [p (Links.last q.old.links)]; exact q.cut.finish
  · rintro x ⟨m,z,n,e⟩
    have a := symm_eq u (q.cut.new.wall m)
    rw [← e,J.symm_apply_apply] at a
    exact q.cut.rim ⟨m,z,n,(H.eq_symm_apply.mp (a.trans (congrArg H.symm e)))⟩
  apply disjoint_left.mpr
  rintro x m ⟨z,n,e⟩
  have a := symm_eq u (q.cut.new.wall m)
  rw [← e,J.symm_apply_apply] at a
  exact disjoint_left.mp q.cut.free m ⟨z,n,H.eq_symm_apply.mp (a.trans (congrArg H.symm e))⟩

theorem Cell.trim_fixed {A B : Set Sphere} (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t)
    (z : Fence K W) (o : IsOpen U) (m : K.curve '' Icc a b ⊆ U)
    (x : A ∈ 𝓝 (onK K a)) (y : B ∈ 𝓝 (onK K b)) :
    ∃ J L P d e M, Trim K J S I O L P a b d e M ∧ EqOn J H S ∧ EqOn J H W ∧
      pane J d ⊆ A ∧ pane J e ⊆ B ∧ shell d e M ⊆ J '' U := by
  obtain ⟨J,d,e,M,h,eq,ex,t,u,v,w⟩ := s.sector.sleeve_fixed z p o m
    (X := OnePoint.some ⁻¹' A) (Y := OnePoint.some ⁻¹' B)
    (OnePoint.continuous_coe.tendsto _ x) (OnePoint.continuous_coe.tendsto _ y)
  obtain ⟨L,P,q⟩ := placed_cell h t.through s.lt s.short
  refine ⟨J,L,P,d,e,M,⟨s.rechart h eq,t,q⟩,eq,ex,?_,?_,w⟩
  · exact (image_mono u).trans (by rw [place_image]; exact image_preimage_subset _ _)
  exact (image_mono v).trans (by rw [place_image]; exact image_preimage_subset _ _)

theorem Cell.divide_fixed (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t)
    (z : Fence K W) (i : a < l) (j : l < r) (m : r < b) :
    ∃ t ∈ Ioo l r, ∃ J d e f L P R Q, Cell K J S I O a b ∧ EqOn J H S ∧ EqOn J H W ∧
      SectionAt K J S a t b d e f ∧ Cell K J (Piece J f d) L P a t ∧
      Cell K J (Piece J f e) R Q t b ∧ Banks.Cut (pane J d) (pane J e) (pane J f) I O L P R Q := by
  obtain ⟨t,n,J,d,e,f,h,w,ex,k⟩ := dividing_fixed z p s.made s.links i j m s.short
  have a0 := i.trans n.1
  have b0 := n.2.trans m
  obtain ⟨L,P,q⟩ := placed_cell h k.left a0 (b0.trans s.short)
  obtain ⟨R,Q,v⟩ := placed_cell h k.right b0 (by linarith [s.short])
  have z := s.rechart h w
  exact ⟨_,n,_,_,_,_,_,_,_,_,z,w,ex,k,q,v,partition z a0 b0 k q v⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionJoin -/
section

/-! # Removing the common disk of two consecutive cells -/
namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section
variable {S T K M N : Set R3} {x y z : R3} {h i k d e : Plane → R3}

theorem join_at_disk (p : Capped S M h i) (q : Capped T N i k)
    (a : Through K S x z) (b : Through K T z y) (l : x ∈ face h)
    (r : y ∈ face k) (m : z ∈ face i) (e : S ∩ T ⊆ panel i)
    (t : Disjoint (panel h) (panel k)) :
    ∃ d g, Slice K (panel d ∪ panel g) x y z d g i ∧
      panel i ∪ panel d = S ∧ panel i ∪ panel g = T ∧
      panel h ⊆ panel d ∧ panel k ⊆ panel g := by
  obtain ⟨d,u,w⟩ := p.swap.cut
  obtain ⟨g,v,j⟩ := q.cut
  have dis : Disjoint (face d) (panel g) := disjoint_left.mpr fun _ x y =>
    disjoint_left.mp u.symm.miss x (e ⟨u.right (face_sub _ x),v.right y⟩)
  have cut : Divide (panel d ∪ panel g) d g :=
    ⟨⟨u.b,v.b,u.eq.symm.trans v.eq,dis.mono_right (face_sub _)⟩,rfl⟩
  have hd : panel h ⊆ panel d := w.symm ▸ subset_union_left
  have kg : panel k ⊆ panel g := j.symm ▸ subset_union_left
  have xi := disjoint_left.mp p.sep (face_sub _ l)
  have yi := disjoint_right.mp q.sep (face_sub _ r)
  have x0 := u.symm.out (p.sub (face_sub _ l)) xi
  have y0 := v.symm.out (q.swap.sub (face_sub _ r)) yi
  have free : Disjoint (face i) (panel d ∪ panel g) := disjoint_union_right.mpr ⟨u.miss,v.miss⟩
  have new : Through K (panel d ∪ panel g) x y := by
    refine ⟨cut.round,fun e => disjoint_left.mp t (face_sub _ l) (e.symm ▸ face_sub _ r),
      a.first.transfer ((u.symm.near x0).trans (cut.near x0).symm),
      b.last.transfer ((v.symm.near y0).trans (cut.symm.near y0).symm),?_⟩
    intro w n s
    have ne : w ≠ z := fun e => disjoint_left.mp free m (e ▸ n)
    exact n.imp (fun h => (a.only _ (u.right h) s).resolve_right ne)
      (fun h => (b.only _ (v.right h) s).resolve_left ne)
  exact ⟨d,g,⟨new,cut,x0,y0,p.right,m,u.eq,free,u.union ▸ a,v.union ▸ b⟩,
    u.union.symm,v.union.symm,hd,kg⟩

end
end Tame.Cut
end

/-! ## Intrexagon.SubdivisionContact -/
section

/-! # A smaller cell can touch the old boundary only at its proper end -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S D : Set Space} {a b u v t l r : ℝ}
  {I O L R P Q : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {h k i j : Plane → R3} {x y : R3}
attribute [local instance] Double.metric
variable {L' R' P' Q' : Set Sphere}

theorem place_out {D : Set Sphere} :
    place H x ∈ D ↔ x ∈ H '' (OnePoint.some ⁻¹' D) :=
  ⟨fun y => ⟨_,y,H.apply_symm_apply _⟩,by
    rintro ⟨v,h,rfl⟩
    rwa [place_apply]⟩

theorem Trim.contact (p : Trim K H S I O L P a b d e M)
    (m : x ∈ shell d e M) (n : place H x ∈ closure O) :
    x ∈ panel d ∪ panel e := p.cut.meet.subset ⟨m,place_out.mp n⟩

theorem Trim.limit (p : Trim K H S I O L P a b d e M)
    (m : x ∈ shell d e M) : place H x ∈ closure L :=
  p.small.split.left.limit (by rw [reduced,placed]; exact mem_image_of_mem _ m)

theorem mid_inside (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (l : a < t) (r : t < b) : MapsTo (place H) (face f) I := by
  apply image_subset_iff.mp
  refine s.split.fills (c.disk.connected.image _ (place_open H).continuous.continuousOn) ?_
    ⟨onK K t,⟨_,c.middle,place_apply H _⟩,s.arc (show t ∈ Ioo a b from ⟨l,r⟩)⟩
  rw [← place_image H S]
  exact disjoint_image_of_injective (place_inj H) c.free

theorem meet_common (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Trim K H (Piece H f d) L P L' P' a t h i M)
    (v : Trim K H (Piece H f e) R Q R' Q' t b i k N)
    (ha : panel h ⊆ face d) :
    shell h i M ∩ shell i k N ⊆ panel i := by
  rintro x ⟨m,n⟩
  have j := closure_mono v.sub (v.limit n)
  have l := closure_mono q.swap.inner j
  apply (p.contact m l).resolve_left
  intro g
  have a : place H x ∈ pane H d := mem_image_of_mem _ (face_sub _ (ha g))
  have b : place H x ∉ pane H e := mt (place_inj H).mem_set_image.mp
    (disjoint_left.mp c.cap.miss (ha g))
  exact q.right.opposite.subset j (q.outside a b)

theorem old_contact (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Trim K H (Piece H f d) L P L' P' a t h i M)
    (v : Trim K H (Piece H f e) R Q R' Q' t b i k N)
    (mi : panel i ⊆ face f) (m : x ∈ shell h i M ∪ shell i k N)
    (n : place H x ∈ closure O) : x ∈ panel h ∪ panel k := by
  have h : x ∉ panel i := fun u => s.split.swap.opposite.subset n
    (mid_inside s c p.old.lt v.old.lt (mi u))
  exact m.imp (fun j => (p.contact j (closure_mono q.guard n)).resolve_right h)
    (fun j => (v.contact j (closure_mono q.guard' n)).resolve_left h)

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionChain -/
section

/-! # Finite subdivisions by successive cross sections -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O A B L R P Q : Set Sphere} {M N : Set R3} {d e f : Plane → R3}
open Tame.Cut
open Poly
variable {V X Z : Set R3} {h k i j : Plane → R3} {x y : R3} {ε : ℝ}
attribute [local instance] Double.metric
variable {L' R' P' Q' : Set Sphere}

/-- A leaf has small closed diameter. At a node the two closed balls
cover the parent and intersect in precisely one passage disk. -/
inductive Chain (K : Knot) (H : Space ≃ₜ R3) (ε : ℝ) :
    Set Space → Set Sphere → Set Sphere → ℝ → ℝ → (Plane → R3) → (Plane → R3) → Prop
| leaf {S : Set Space} {I O : Set Sphere} {a b : ℝ} {h k : Plane → R3}
    (s : Cell K H S I O a b) (m : ∀ x ∈ closure I, ∀ y ∈ closure I, dist x y < ε) :
    Chain K H ε S I O a b h k
| step {S : Set Space} {I O L P R Q : Set Sphere} {a t b : ℝ} {d e f h k : Plane → R3}
    (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (left : Disjoint (panel h) (panel f)) (right : Disjoint (panel f) (panel k))
    (l : Chain K H ε (Piece H f d) L P a t h f)
    (r : Chain K H ε (Piece H f e) R Q t b f k) :
    Chain K H ε S I O a b h k

theorem trim_of_contact (s : Cell K H S I O a b)
    (p : Through (H '' range K.curve) V (H (K.curve a)) (H (K.curve b)))
    (u : Disk h) (v : Disk k) (z : Disjoint (panel h) (panel k))
    (l : panel h ⊆ H '' S) (r : panel k ⊆ H '' S) (l' : panel h ⊆ V) (r' : panel k ⊆ V)
    (m : H (K.curve a) ∈ face h) (n : H (K.curve b) ∈ face k)
    (w : ∀ x ∈ V, place H x ∈ closure O → x ∈ panel h ∪ panel k) :
    ∃ L P M, Trim K H S I O L P a b h k M ∧ shell h k M = V := by
  obtain ⟨M,j,c,t⟩ := cap_new (X := H '' (OnePoint.some ⁻¹' closure O)) p.round u v z
    l' r' (fun _ h => w _ h.1 (place_out.mpr h.2))
  have free : Disjoint M (H '' range K.curve) := by
    refine disjoint_left.mpr fun x h y => ?_
    rcases p.only _ (j.wall h) y with r|r
    · exact disjoint_right.mp j.miss h (r.symm ▸ m)
    exact disjoint_right.mp j.swap.miss h (r.symm ▸ n)
  have eq : V = shell h k M := j.union
  rw [eq] at j
  have sl : Sleeve (H '' range K.curve) (H '' S) (H '' (OnePoint.some ⁻¹' closure O))
      (H (K.curve a)) (H (K.curve b)) h k M :=
    ⟨s.links,s.sector.side H,l,r,m,n,c,j,t,free⟩
  obtain ⟨L,P,y⟩ := placed_cell s.made sl.through s.lt s.short
  exact ⟨_,_,_,⟨s,sl,y⟩,eq.symm⟩

theorem join_chains (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Trim K H (Piece H f d) L P L' P' a t h i M)
    (v : Trim K H (Piece H f e) R Q R' Q' t b i k N)
    (ha : panel h ⊆ face d) (kb : panel k ⊆ face e) (mi : panel i ⊆ face f)
    (u : Chain K H ε (reduced H h i M) L' P' a t h i)
    (w : Chain K H ε (reduced H i k N) R' Q' t b i k) :
    ∃ A B Z, Trim K H S I O A B a b h k Z ∧ Chain K H ε (reduced H h k Z) A B a b h k := by
  have dis := c.cap.dis.mono ha kb
  obtain ⟨d₁,d₂,y,eq,eq',j,l⟩ := join_at_disk p.cut.new v.cut.new p.cut.through
    v.cut.through p.cut.start v.cut.finish p.cut.finish (meet_common c q p v ha) dis
  have n : panel d₁ ∪ panel d₂ ⊆ shell h i M ∪ shell i k N :=
    union_subset_union (subset_union_right.trans eq.subset) (subset_union_right.trans eq'.subset)
  obtain ⟨A,B,Z,r,m⟩ := trim_of_contact s y.old p.cut.new.left v.cut.new.right dis
    ((ha.trans (face_sub _)).trans c.cap.left) ((kb.trans (face_sub _)).trans c.cap.right)
    (j.trans subset_union_left) (l.trans subset_union_right) p.cut.start v.cut.finish
    (fun _ h => old_contact s c q p v mi (n h))
  have cr : SectionAt K H (reduced H h k Z) a t b d₁ d₂ i := by
    rw [SectionAt,reduced,image_preimage_eq _ H.surjective,m]
    exact y
  have x := p.small
  have z := v.small
  rw [reduced,← eq] at x u
  rw [reduced,← eq'] at z w
  exact ⟨A,B,Z,r,Chain.step r.small cr (partition r.small p.old.lt v.old.lt cr x z)
    p.cut.new.sep v.cut.new.sep u w⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionSize -/
section

/-! # A uniform bound on the sizes of the closed leaves -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S W : Set Space} {a b u v t l r : ℝ}
  {I O A L P : Set Sphere} {M : Set R3} {d e g : Plane → R3}
open Tame.Cut
open Poly
variable {h k i j : Plane → R3} {x y : R3} {ε δ : ℝ}
attribute [local instance] Double.metric

def Tiny (ε : ℝ) (A : Set Sphere) := ∀ x ∈ A, ∀ y ∈ A, dist x y < ε

def Short (K : Knot) (a b ε : ℝ) : Prop :=
  ∃ (x : Space) (r t : ℝ), 0 < r ∧ b < t ∧ t < a+1 ∧
    K.curve t ∉ ball x r ∧ K.curve '' Icc a b ⊆ ball x r ∧ Tiny ε (capAt x r)

theorem short_range (K : Knot) (l r : ℝ) (p : 0 < ε) :
    ∃ δ > 0, ∀ a b, l ≤ a → a < b → b ≤ r → b-a < δ → Short K a b ε := by
  have n (x : ℝ) : ∃ d > 0, K.curve (x+1/2) ∉ ball (K.curve x) d ∧
      Tiny ε (capAt (K.curve x) d) := by
    have t : K.curve x ≠ K.curve (x+1/2) := Ray.knot_distinct K (by linarith) (by linarith)
    obtain ⟨d,h,s⟩ := Metric.mem_nhds_iff.mp (inter_mem
      (isClosed_singleton.isOpen_compl.mem_nhds (show K.curve x ∉ {K.curve (x+1/2)} from t))
      ((OnePoint.continuous_coe.tendsto (K.curve x)) (ball_mem_nhds _ (half_pos p))))
    refine ⟨d,h,fun m => (s m).1 rfl,?_⟩
    rintro _ ⟨y,k,rfl⟩ _ ⟨z,j,rfl⟩
    have a : dist (↑y : Sphere) ↑(K.curve x) < ε/2 := (s k).2
    have b : dist (↑z : Sphere) ↑(K.curve x) < ε/2 := (s j).2
    exact lt_of_le_of_lt (dist_triangle_right _ _ (↑(K.curve x) : Sphere)) (by linarith)
  choose d h m g using n
  let W (x : ℝ) := Ioo (x-1/2) (x+1/2) ∩ K.curve ⁻¹' ball (K.curve x) (d x)
  have o (x) : IsOpen (W x) := isOpen_Ioo.inter (isOpen_ball.preimage K.continuous)
  obtain ⟨δ,t,y⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := l) (b := r)) o
    (fun x _ => mem_iUnion.mpr ⟨x,⟨by constructor <;> linarith,show K.curve x ∈ ball (K.curve x) (d x) from mem_ball_self (h x)⟩⟩)
  refine ⟨δ,t,?_⟩
  intro a b u v w z
  obtain ⟨x,s⟩ := y a ⟨u,v.le.trans w⟩
  have i : Icc a b ⊆ W x := by
    intro t n
    apply s
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr n.1)]
    exact by linarith [n.2]
  exact ⟨_,_,x+1/2,h x,(i (right_mem_Icc.mpr v.le)).1.2,
    by linarith [(i (left_mem_Icc.mpr v.le)).1.1],m x,image_subset_iff.mpr (fun _ t => (i t).2),g x⟩

theorem Short.tiny {x : Space} (q : Trim K H S I O L P a b d e M)
    (p : 0 < r) (n : b < t) (j : t < a+1) (k : K.curve t ∉ ball x r)
    (m : shell d e M ⊆ H '' ball x r) (z : Tiny ε (capAt x r)) : Tiny ε (closure L) := by
  have sub := q.bounds p n j k m
  exact fun y i w v => z y (sub i) w (sub v)

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionReady -/
section

/-! # An end prescription stable under later choices of coordinates -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S D W : Set Space} {a b u v t l r : ℝ}
  {I O L P Q : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {V X Y : Set R3} {h k i j : Plane → R3} {x y : R3} {ε : ℝ}
attribute [local instance] Double.metric

structure EndAt (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (a : ℝ)
    (X : Set R3) (d : Plane → R3) : Prop where
  disk : Disk d
  mark : H (K.curve a) ∈ face d
  sub : panel d ⊆ H '' S
  size : panel d ⊆ X

def Ready (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O : Set Sphere) (a b ε : ℝ) :=
  ∃ X ∈ 𝓝 (H (K.curve a)), ∃ Y ∈ 𝓝 (H (K.curve b)), ∀ d e,
    EndAt K H S a X d → EndAt K H S b Y e →
    ∃ L P M, Trim K H S I O L P a b d e M ∧ Chain K H ε (reduced H d e M) L P a b d e

def Prepared (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O : Set Sphere) (a b ε : ℝ) (W : Set Space) :=
  ∃ (J : Space ≃ₜ R3) (D : Set Space), PL.Made J ∧ EqOn J H (S ∪ W) ∧
    Fence K D ∧ S ∪ W ⊆ D ∧ ∀ G : Space ≃ₜ R3, PL.Made G → EqOn G J D → Ready K G S I O a b ε

theorem available (p : Round V) (m : x ∈ V) (u : X ∈ 𝓝 x) :
    ∃ d, Disk d ∧ x ∈ face d ∧ panel d ⊆ V ∧ panel d ⊆ X := by
  obtain ⟨d,e,l,r,t⟩ := patch p m u
  exact ⟨d,l.a,r,l.left,t⟩

theorem eligible (p : Round V) (m : Disk d) (q : panel d ⊆ V) (n : x ∈ face d) :
    ∃ X ∈ 𝓝 x, V ∩ X ⊆ panel d := by
  obtain ⟨e,h,t⟩ := p.other m q
  have r : Divide V d e := ⟨h,t⟩
  exact ⟨_,(r.near n : ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ panel d),fun _ a => a.2.mp a.1⟩

theorem Short.prepared (z : Short K a b ε) (s : Cell K H S I O a b)
    (p : ∀ t, BoxAt K t) (w : Fence K W) : Prepared K H S I O a b ε W := by
  obtain ⟨x,r,t,y,n,j,k,m,g⟩ := z
  obtain ⟨J,L,P,d,e,M,q,u,v,_,_,h⟩ := s.trim_fixed p w isOpen_ball m univ_mem univ_mem
  have f := (links_fence s.links).join w
  have f' := links_fence q.small.links
  refine ⟨J,_,q.old.made,u.union v,f.join f',subset_union_left,?_⟩
  intro G made eq
  have a₀ := eq.mono (show S ⊆ (S ∪ W) ∪ reduced J d e M from
    subset_union_left.trans subset_union_left)
  have b₀ := eq.mono (show reduced J d e M ⊆ _ from subset_union_right)
  have b : shell d e M ⊆ G '' ball x r := by
    intro y l
    obtain ⟨z,w,rfl⟩ := h l
    exact ⟨z,w,b₀ (show z ∈ reduced J d e M from l)⟩
  have a := q.rechart made a₀ b₀
  obtain ⟨X,i,l⟩ := eligible a.cut.old.round a.cut.new.left a.cut.front a.cut.start
  obtain ⟨Y,v,r⟩ := eligible a.cut.old.round a.cut.new.right a.cut.back a.cut.finish
  refine ⟨_,i,_,v,?_⟩
  intro e f j₀ k₀
  obtain ⟨L,P,N,Q,n'⟩ := a.prescribe isOpen_ball b j₀.disk k₀.disk j₀.mark k₀.mark
    ((subset_inter j₀.sub j₀.size).trans l) ((subset_inter k₀.sub k₀.size).trans r)
  exact ⟨L,P,N,Q,Chain.leaf Q.small (Short.tiny Q y n j k n' g)⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionStep -/
section

/-! # Compatibility of prescriptions across a new partition disk -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H : Space ≃ₜ R3} {S D : Set Space} {a b u v t l r : ℝ}
  {I O A B L R P Q : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {X Y C : Set R3} {h k i j : Plane → R3} {x y : R3} {ε : ℝ}
attribute [local instance] Double.metric

theorem Ready.join (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Ready K H (Piece H f d) L P a t ε) (v : Ready K H (Piece H f e) R Q t b ε) :
    Ready K H S I O a b ε := by
  obtain ⟨X,x,A,i,left⟩ := p
  obtain ⟨B,j,Y,y,right⟩ := v
  have d' := c.cap.b.compact.isClosed.isOpen_compl.mem_nhds
    (disjoint_left.mp c.cap.miss c.mark)
  have e' := c.cap.a.compact.isClosed.isOpen_compl.mem_nhds
    (disjoint_left.mp c.cap.symm.miss c.next)
  have m := c.cap.a.compact.isClosed.isOpen_compl.mem_nhds
    (disjoint_left.mp c.front.miss c.middle)
  obtain ⟨u,ud,um,us,un⟩ := available c.front.round (c.front.left (face_sub _ c.middle))
    (inter_mem (inter_mem i j) m)
  have ui : panel u ⊆ face f := fun _ h => c.front.out (us h) (un h).2
  have u0 : EndAt K H (Piece H f d) t A u :=
    ⟨ud,um,by rw [Piece,image_preimage_eq _ H.surjective]; exact us,un.trans
      (inter_subset_left.trans inter_subset_left)⟩
  have u1 : EndAt K H (Piece H f e) t B u :=
    ⟨ud,um,by rw [Piece,image_preimage_eq _ H.surjective]; exact (ui.trans (face_sub _)).trans subset_union_left,
      un.trans (inter_subset_left.trans inter_subset_right)⟩
  refine ⟨_,inter_mem x d',_,inter_mem y e',?_⟩
  intro h k r w
  have l : panel h ⊆ face d := fun _ n => c.cap.out (r.sub n) (r.size n).2
  have g : panel k ⊆ face e := fun _ n => c.cap.symm.out (w.sub n) (w.size n).2
  have h0 : EndAt K H (Piece H f d) a X h := by
    refine ⟨r.disk,r.mark,?_,r.size.trans inter_subset_left⟩
    rw [Piece,image_preimage_eq _ H.surjective]
    exact (l.trans (face_sub _)).trans subset_union_right
  have k0 : EndAt K H (Piece H f e) b Y k := by
    refine ⟨w.disk,w.mark,?_,w.size.trans inter_subset_left⟩
    rw [Piece,image_preimage_eq _ H.surjective]
    exact (g.trans (face_sub _)).trans subset_union_right
  obtain ⟨A,C,M,j,t⟩ := left h u h0 u0
  obtain ⟨B,D,N,z,n⟩ := right u k u1 k0
  exact join_chains s c q j z l g ui t n

theorem anchored (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (p : Cell K H (Piece H f d) L P a t) (q : Cell K H (Piece H f e) R Q t b)
    (m : PL.Made G) (u : EqOn G H S) (v : EqOn G H (Piece H f d)) (w : EqOn G H (Piece H f e))
    (left : Ready K G (Piece H f d) L P a t ε)
    (right : Ready K G (Piece H f e) R Q t b ε) : Ready K G S I O a b ε := by
  have old := s.rechart m u
  have l := p.rechart m v
  have r := q.rechart m w
  have i : Piece G f d = Piece H f d := pre_eq v
  have j : Piece G f e = Piece H f e := pre_eq w
  rw [← i] at l left
  rw [← j] at r right
  have lc := l.links
  have rc := r.links
  rw [Links,Piece,image_preimage_eq _ G.surjective] at lc rc
  have z : SectionAt K G S a t b d e f := by
    refine ⟨old.links,?_,?_,?_,c.disk,?_,c.border,?_,lc,rc⟩
    · rw [u.image_eq]; exact c.cap
    · rw [u (Links.first s.links)]; exact c.mark
    · rw [u (Links.last s.links)]; exact c.next
    · rw [v (Links.last p.links)]; exact c.middle
    rw [u.image_eq]; exact c.free
  exact Ready.join old z (partition old p.lt q.lt z l r) left right

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionInduction -/
section

/-! # Iterating the cut in the middle third
Both halves are prepared before prescribing their common end.
The later choice of coordinates preserves all earlier templates. -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S D W : Set Space} {a b u v t l r : ℝ}
  {I O B L R P Q : Set Sphere} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {Z : Set R3} {h k i j : Plane → R3} {x : R3} {ε δ : ℝ}
attribute [local instance] Double.metric

theorem prepare (p : ∀ t, BoxAt K t) (n : ℕ) (s : Cell K H S I O a b)
    (w : Fence K W) (q : ∀ u v, a ≤ u → u < v → v ≤ b → v-u < δ → Short K u v ε)
    (z : (2/3:ℝ)^n * (b-a) < δ) :
    Prepared K H S I O a b ε W := by
  induction n generalizing W S H I O a b with
  | zero =>
    rw [pow_zero,one_mul] at z
    exact (q a b le_rfl s.lt le_rfl z).prepared s p w
  | succ n ih =>
    obtain ⟨t,h,J,d,e,f,L,P,R,Q,c,i,j,k,l,r,_⟩ := s.divide_fixed p w
      (l := (2*a+b)/3) (r := (a+2*b)/3) (by linarith [s.lt])
      (by linarith [s.lt]) (by linarith [s.lt])
    rw [pow_succ,mul_assoc] at z
    have bounds (x : ℝ) (h : x ≤ (2/3)*(b-a)) : (2/3:ℝ)^n * x < δ :=
      (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt z
    have base := (links_fence s.links).join w
    obtain ⟨J₁,D,m,u,F,g,left⟩ := ih l ((links_fence r.links).join base)
      (fun u v a b c => q u v a b (c.trans r.lt.le)) (bounds _ (by linarith [h.2]))
    have er := u.mono (show Piece J f e ⊆ _ from subset_union_left.trans subset_union_right)
    obtain ⟨J₂,E,n₁,v,Z,b₀,right⟩ := ih (r.rechart m er) F
      (fun u v a b c => q u v (l.lt.le.trans a) b c) (bounds _ (by linarith [h.1]))
    have a₀ : S ∪ W ⊆ Piece J f d ∪ (Piece J f e ∪ (S ∪ W)) :=
      subset_union_right.trans subset_union_right
    have sub : D ⊆ E := subset_union_right.trans b₀
    have D₀ := (a₀.trans g).trans sub
    have E₀ : EqOn J₂ J₁ D := v.mono subset_union_right
    refine ⟨J₂,E,n₁,((E₀.mono (a₀.trans g)).trans (u.mono a₀)).trans (i.union j),Z,D₀,?_⟩
    intro G made eq
    have l₀ := (eq.mono sub).trans E₀
    have B := (l₀.mono g).trans u
    exact anchored c k l r made (B.mono (subset_union_left.trans a₀))
      (B.mono subset_union_left) (B.mono (subset_union_left.trans subset_union_right))
      (left G made l₀) (right G made eq)

theorem Cell.prepared (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t) (z : 0 < ε)
    (f : Fence K W) : Prepared K H S I O a b ε W := by
  obtain ⟨δ,h,q⟩ := short_range K a b z
  obtain ⟨n,j⟩ := exists_pow_lt_of_lt_one (div_pos h (sub_pos.mpr s.lt))
    (by norm_num : (2/3:ℝ) < 1)
  exact prepare p n s f q ((lt_div_iff₀ (sub_pos.mpr s.lt)).mp j)

end
end Tame.Subdivision
end

/-! ## Intrexagon.SubdivisionFinish -/
section

/-! # The fine winding-one subdivision theorem
The chain is built by bisection of the old passage ball, followed by
trimming its leaves. Successive leaves are attached along prescribed
disks. For the winding calculation the chain and the complementary
old ball are the two halves of a single product chart. -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S D : Set Space} {a b u t l r : ℝ}
  {I O A B L R P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {X Y : Set R3} {h k i j : Plane → R3} {x : R3} {ε : ℝ}
attribute [local instance] Double.metric

theorem Chain.near (p : Chain K H ε S I O a b h k) :
    a < b ∧ ∀ x ∈ closure I, ∃ t ∈ Icc a b, dist x (onK K t) < ε := by
  induction p with
  | leaf s m =>
    refine ⟨s.lt,fun x n => ⟨_,left_mem_Icc.mpr s.lt.le,m _ n _ (s.split.left.limit s.first)⟩⟩
  | step s _ q _ _ _ _ l r =>
    refine ⟨s.lt,fun x n => ?_⟩
    rcases q.cover.symm.subset n with i|i
    · obtain ⟨t,j,k⟩ := l.2 _ i
      exact ⟨t,⟨j.1,j.2.trans r.1.le⟩,k⟩
    obtain ⟨t,j,k⟩ := r.2 _ i
    exact ⟨t,⟨l.1.le.trans j.1,j.2⟩,k⟩

theorem end_available (s : Cell K H S I O a b) (n : X ∈ 𝓝 (H (K.curve a))) :
    ∃ d, EndAt K H S a X d :=
  (available s.links.round (mem_image_of_mem H s.links.first) n).imp fun _ j => ⟨j.1,j.2.1,j.2.2.1,j.2.2.2⟩

/-- Any sufficiently small prescribed polygonal end disks are allowed.
The two neighborhoods of the endpoints may also be prescribed in
the original compactified space. The closed tube consists of the
subdivided sleeve and the complementary old ball. -/
theorem Cell.subdivision (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t) (z : 0 < ε)
    (m : A ∈ 𝓝 (onK K a)) (n : B ∈ 𝓝 (onK K b)) :
    ∃ (J : Space ≃ₜ R3), PL.Made J ∧ EqOn J H S ∧
    ∃ X ∈ 𝓝 (J (K.curve a)), ∃ Y ∈ 𝓝 (J (K.curve b)),
      (∃ d, EndAt K J S a X d) ∧ (∃ e, EndAt K J S b Y e) ∧
      ∀ d e, EndAt K J S a X d → EndAt K J S b Y e →
        pane J d ⊆ A ∧ pane J e ⊆ B ∧
        ∃ L P M, Trim K J S I O L P a b d e M ∧
          Chain K J ε (reduced J d e M) L P a b d e ∧
          (∀ x ∈ closure L, ∃ t ∈ Icc a b, dist x (onK K t) < ε) ∧
          ∃ R s w, Solid J R L O d e s ∧ Reads K R w := by
  obtain ⟨J,D,j,u,_,_,r⟩ := s.prepared p z (links_fence s.links)
  have e := u.mono (show S ⊆ S ∪ S from subset_union_left)
  obtain ⟨X,i,Y,l,q⟩ := r J j (fun _ _ => rfl)
  have t := s.rechart j e
  have g : place J ⁻¹' A ∈ 𝓝 (J (K.curve a)) :=
    (place_open J).continuous.continuousAt.preimage_mem_nhds (by rw [place_apply]; exact m)
  have f : place J ⁻¹' B ∈ 𝓝 (J (K.curve b)) :=
    (place_open J).continuous.continuousAt.preimage_mem_nhds (by rw [place_apply]; exact n)
  refine ⟨_,j,e,_,inter_mem i g,_,inter_mem l f,end_available t (inter_mem i g),
    end_available t.swap (inter_mem l f),?_⟩
  intro d e a b
  obtain ⟨L,P,M,c,g⟩ := q d e {a with size := a.size.trans inter_subset_left}
    {b with size := b.size.trans inter_subset_left}
  obtain ⟨R,s,k⟩ := c.solid
  obtain ⟨w,h⟩ := c.winding k
  exact ⟨image_subset_iff.mpr (a.size.trans inter_subset_right),
    image_subset_iff.mpr (b.size.trans inter_subset_right),L,P,M,c,g,g.near.2,R,s,w,k,h⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.TurnoverCoord -/
section

/-! # PL coordinates in an arbitrary cubical shell -/
namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x : R3} {S : Set R3} {t u h a b k : ℝ}

def alter (k h : ℝ) (x : R3) : R3 :=
  (clip k h x.1,clip k h x.2.1,clip k h x.2.2)

theorem change_norm (p : 0 < k) (n : 0 ≤ h) (x : R3) : ‖alter k h x‖ = clip k h ‖x‖ := by
  simp only [alter,Prod.norm_def,Real.norm_eq_abs,clip_abs p n,(clip_mono p h).map_max]

theorem change_back (p : 0 < k) (n : 0 ≤ h) (x : R3) :
    alter k⁻¹ h (alter k h x) = x := by simp [alter,clip_back p n]

theorem change_cont {U : Type*} [TopologicalSpace U] {s : U → ℝ} {f : U → R3}
    (k : ℝ) (a : Continuous s) (b : Continuous f) :
    Continuous (fun x => alter k (s x) (f x)) := by unfold alter clip; fun_prop

theorem change_form {s : R3 → ℝ} {f : R3 → R3} (k : ℝ) (a : Form S s) (b : Form S f) :
    Form S (fun x => alter k (s x) (f x)) := by
  exact (a.clip k b.fst).prod (a.pairClip k b.snd)

end
end Tame.Turnover
end

/-! ## Intrexagon.TurnoverShell -/
section

/-! # Reversing a shell without changing the angular coordinate -/
namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x : R3} {r t u h b : ℝ}

def ring (r : ℝ) := {x : R3 | r ≤ ‖x‖ ∧ ‖x‖ ≤ r⁻¹}
def index (r : ℝ) := r⁻¹ ^ 2
def outer (r : ℝ) (x : R3) := alter (index r) (r⁻¹-‖x‖) x
def reverse (r : ℝ) (x : R3) := alter (index r)⁻¹ (‖x‖-r) (outer r x)

theorem ip (p : 0 < r) : 0 < index r := by unfold index; positivity

theorem index_eq (p : 0 < r) : index r * r = r⁻¹ := by
  rw [index,sq,mul_assoc,inv_mul_cancel₀ p.ne',mul_one]

theorem top (p : 0 < r) (m : r ≤ t) (n : t ≤ r⁻¹) :
    clip (index r) (r⁻¹-t) t = r⁻¹ := by
  have h := mul_le_mul_of_nonneg_left m (ip p).le
  rw [index_eq p] at h
  rw [clip,add_sub_cancel,min_eq_left h,max_eq_right ((sub_le_self _ (sub_nonneg.mpr n)).trans n)]

theorem outer_norm (p : 0 < r) (m : x ∈ ring r) : ‖outer r x‖ = r⁻¹ := by
  rw [outer,change_norm (ip p) (sub_nonneg.mpr m.2),top p m.1 m.2]

theorem reverse_bounds (m : x ∈ ring r) :
    r ≤ r⁻¹-(‖x‖-r) ∧ r⁻¹-(‖x‖-r) ≤ r⁻¹ :=
  ⟨le_sub_comm.mpr (sub_le_sub_right m.2 _),sub_le_self _ (sub_nonneg.mpr m.1)⟩

theorem reverse_norm (p : 0 < r) (m : x ∈ ring r) : ‖reverse r x‖ = r⁻¹-(‖x‖-r) := by
  obtain ⟨l,u⟩ := reverse_bounds m
  rw [reverse,change_norm (inv_pos.mpr (ip p)) (sub_nonneg.mpr m.1),outer_norm p m]
  have b := clip_back (ip p) (sub_nonneg.mpr u) (r⁻¹-(‖x‖-r))
  rwa [top p l u,sub_sub_cancel] at b

theorem reverse_mem (p : 0 < r) (m : x ∈ ring r) : reverse r x ∈ ring r := by
  change r ≤ ‖reverse r x‖ ∧ ‖reverse r x‖ ≤ r⁻¹
  rw [reverse_norm p m]
  exact reverse_bounds m

theorem inv (p : 0 < r) (m : x ∈ ring r) : reverse r (reverse r x) = x := by
  have e := change_back (inv_pos.mpr (ip p)) (sub_nonneg.mpr m.1) (outer r x)
  rw [inv_inv] at e
  have s : outer r (reverse r x) = outer r x := by
    rw [outer,reverse_norm p m,sub_sub_cancel]
    exact e
  rw [reverse,reverse_norm p m,s,sub_sub,sub_add_cancel]
  exact change_back (ip p) (sub_nonneg.mpr m.2) x

theorem rev_form (r : ℝ) : Form univ (reverse r) := by
  have w := Writes.ident (univ : Set R3) id
  exact change_form _ (w.norm3.sub (Writes.const _ id _))
    (change_form _ ((Writes.const _ id _).sub w.norm3) w)

theorem rev_cont (r : ℝ) : Continuous (reverse r) := by
  have u : Continuous (outer r) := change_cont (index r)
    (continuous_const.sub continuous_norm) continuous_id
  exact change_cont _ (continuous_norm.sub continuous_const) u

end
end Tame.Turnover
end

/-! ## Intrexagon.TurnoverRims -/
section

/-! # At the two rims the PL map equals ordinary inversion -/
namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x y : R3} {r t u h a k : ℝ}
open WeakSakuma.Puncture

theorem alter_zero (k : ℝ) (x : R3) : alter k 0 x = x := by simp [alter,clip]

theorem low (p : 0 < r) (j : r ≤ r⁻¹) (e : ‖x‖ = r) :
    reverse r x = invAt 0 x := by
  have u : 1 ≤ index r := by
    apply (mul_le_mul_iff_left₀ p).mp
    rw [one_mul,index_eq p]; exact j
  have c (t : ℝ) (m : |t| ≤ r) : clip (index r) (r⁻¹-r) t = index r * t := by
    have h := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr u)
    rw [sub_mul _ _ r,one_mul,index_eq p] at h
    have l : |(index r-1)*t| ≤ r⁻¹-r := by rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr u)]; exact h
    rw [sub_mul,one_mul,abs_le] at l
    rw [clip,min_eq_right (sub_le_iff_le_add'.mp l.2),
      max_eq_right (by rw [sub_eq_add_neg,add_comm]; exact le_sub_iff_add_le.mp l.1)]
  have m := e.le
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    max_le_iff,max_le_iff] at m
  rw [reverse,e,sub_self,alter_zero,outer,e,invAt,dist_zero_right,e,sub_zero,add_zero,alter,
      c _ m.1,c _ m.2.1,c _ m.2.2]
  rfl

theorem inv_norm (x : R3) : ‖invAt 0 x‖ = ‖x‖⁻¹ := by simpa using dist_invAt 0 x

theorem rim (p : 0 < r) (m : x ∈ ring r) (e : ‖x‖ = r ∨ ‖x‖ = r⁻¹) :
    reverse r x = invAt 0 x := by
  have j := m.1.trans m.2
  rcases e with t|t
  · exact low p j t
  have n : x ≠ 0 := norm_pos_iff.mp (p.trans_le m.1)
  have v : ‖invAt 0 x‖ = r := by rw [inv_norm,t,inv_inv]
  have a := low p j v
  rw [invAt_twice n] at a
  exact (congrArg (reverse r) a.symm).trans (inv p (show invAt 0 x ∈ ring r from ⟨v.ge,v.trans_le j⟩))

def shell (r : ℝ) : Set World := OnePoint.some '' ring r
theorem ring_compact (r : ℝ) : IsCompact (ring r) := by
  apply (isCompact_closedBall (0:R3) r⁻¹).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact fun _ h => mem_closedBall.mpr (by simpa using h.2)

theorem swap_ring (p : 0 < r) (x : World) (m : x ∈ shell r) :
    involution 0 x ∈ shell r := by
  obtain ⟨y,n,rfl⟩ := m
  have pos := p.trans_le n.1
  change swap (0:R3) y ∈ _
  rw [swap_of_ne (norm_pos_iff.mp pos)]
  apply mem_image_of_mem
  show r ≤ ‖invAt 0 y‖ ∧ ‖invAt 0 y‖ ≤ r⁻¹
  rw [inv_norm]
  exact ⟨(le_inv_comm₀ p pos).mpr n.2,inv_anti₀ p n.1⟩

end
end Tame.Turnover
end

/-! ## Intrexagon.TurnoverWorld -/
section

/-! # A homeomorphism of the compact double that is PL on the shell -/
namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x y z : R3} {r h a b k : ℝ}
open WeakSakuma.Puncture

theorem ring_border (m : (↑x : World) ∈ frontier (shell r)) (i : x ∈ ring r) :
    ‖x‖ = r ∨ ‖x‖ = r⁻¹ := by
  by_contra! n
  have p : r < ‖x‖ := lt_of_le_of_ne i.1 (Ne.symm n.1)
  have q : ‖x‖ < r⁻¹ := lt_of_le_of_ne i.2 n.2
  apply m.2
  apply mem_interior_iff_mem_nhds.mpr
  apply OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds
  filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds p),
    (continuous_norm.tendsto x).eventually (gt_mem_nhds q)] with y a b
  exact ⟨le_of_lt a,le_of_lt b⟩

theorem ambient (p : 0 < r) :
    ∃ E : World ≃ₜ World, E ↑(0:R3) = ∞ ∧ ∀ x ∈ ring r, E ↑x = ↑(reverse r x) := by
  classical
  let Q := (OnePoint.some : R3 → World)
  have h : Fit Q (ring r) (shell r) := Fit.inclusion OnePoint.continuous_coe.continuousOn
    OnePoint.coe_injective.injOn
  let F := Q ∘ reverse r ∘ invFunOn Q (ring r)
  have c : ContinuousOn F (shell r) := (OnePoint.continuous_coe.comp (rev_cont r)).comp_continuousOn
    (h.inverse (ring_compact r)).cont
  have a (x) (i : x ∈ ring r) : F ↑x = ↑(reverse r x) := by
    change Q (reverse r (invFunOn Q (ring r) (Q x))) = _
    rw [h.left i]
  have z := (h.compact (ring_compact r)).isClosed
  let J := involution (0:R3)
  let G := (shell r).piecewise F J
  have y (x) (i : x ∈ ring r) : G ↑x = ↑(reverse r x) :=
    (Set.piecewise_eq_of_mem _ _ _ (mem_image_of_mem Q i)).trans (a x i)
  have k : Continuous G := by
    rw [← continuousOn_univ]
    apply ContinuousOn.piecewise _ (c.mono (by rw [z.closure_eq]; exact inter_subset_right))
      J.continuous.continuousOn
    rintro x ⟨_,m⟩
    obtain ⟨v,i,rfl⟩ := frontier_subset_iff_isClosed.mpr z m
    change F ↑v = swap (0:R3) v
    rw [a _ i,swap_of_ne (norm_pos_iff.mp (p.trans_le i.1)),rim p i (ring_border m i)]
  have b : Involutive G := by
    intro x
    by_cases i : x ∈ shell r
    · obtain ⟨v,i,rfl⟩ := i
      rw [y _ i,y _ (reverse_mem p i),inv p i]
    have n : J x ∉ shell r := fun m =>
      i ((show J (J x) = x from swap_twice _ x) ▸ swap_ring p _ m)
    rw [show G x = J x from Set.piecewise_eq_of_notMem _ _ _ i,
      show G (J x) = J (J x) from Set.piecewise_eq_of_notMem _ _ _ n]
    exact swap_twice _ _
  let E : World ≃ₜ World := ⟨⟨G,G,b,b⟩,k,k⟩
  have m : (↑(0:R3):World) ∉ shell r := by
    rw [shell,OnePoint.coe_injective.mem_set_image]
    exact fun i => p.not_ge (by simpa using i.1)
  exact ⟨E,(Set.piecewise_eq_of_notMem _ F J m).trans (swap_self _),y⟩

end
end Tame.Turnover
end

/-! ## Intrexagon.TurnoverMove -/
section

/-! # Moving the point at infinity with PL control on a prescribed compact set -/
namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x y z : R3} {S : Set R3} {r t u h a b k : ℝ}
open WeakSakuma.Puncture

theorem enclose (k : IsCompact S) (n : x ∉ S) :
    ∃ r > 0, ∀ y ∈ S, y-x ∈ ring r := by
  obtain ⟨a,p,t⟩ := Metric.mem_nhds_iff.mp (k.isClosed.isOpen_compl.mem_nhds n)
  obtain ⟨b,w⟩ := k.isBounded.subset_closedBall x
  let u := max 1 b
  have j : 0 < u := zero_lt_one.trans_le (le_max_left _ _)
  let r := min a u⁻¹
  have v : 0 < r := lt_min p (inv_pos.mpr j)
  refine ⟨r,v,fun y h => ?_⟩
  have i : a ≤ dist y x := le_of_not_gt (fun m => t (mem_ball.mpr m) h)
  have m : b ≤ r⁻¹ := (le_max_right _ _).trans ((le_inv_comm₀ j v).mpr (min_le_right _ _))
  change r ≤ ‖y-x‖ ∧ ‖y-x‖ ≤ r⁻¹
  rw [← dist_eq_norm]
  exact ⟨(min_le_left _ _).trans i,(mem_closedBall.mp (w h)).trans m⟩

theorem move (k : IsCompact S) (n : x ∉ S) :
    ∃ (E : World ≃ₜ World) (g : R3 → R3), E ↑x = ∞ ∧ Form univ g ∧
      ∀ y ∈ S, E ↑y = ↑(g y) := by
  obtain ⟨r,p,j⟩ := enclose k n
  obtain ⟨E,z,w⟩ := ambient p
  let F := (Homeomorph.subRight x).onePointCongr.trans E
  let g (y : R3) := reverse r (y-x)
  have u := (Writes.ident (univ : Set R3) id).sub (Writes.const _ id x)
  have m : Form univ g := (rev_form r).comp u (mapsTo_univ _ _)
  refine ⟨F,g,?_,m,fun y h => w (y-x) (j y h)⟩
  change E ↑(x-x) = _
  rwa [sub_self]

end
end Tame.Turnover
end

/-! ## Intrexagon.TubeRim -/
section

/-! # The lateral faces of the two product charts -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {H : Space ≃ₜ R3} {a b u t l : ℝ} {A L P : Set Sphere} {d e g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane}
variable {p : Domain}

abbrev skin := {p : Domain | ‖p.2‖ = 1}
abbrev flank := {x : R3 | x ∈ box ∧ ‖x.2‖ = 1}

theorem skin_compact : IsCompact skin := compact_tube.of_isClosed_subset
  (isClosed_eq continuous_snd.norm continuous_const) (fun _ m => le_of_eq m)

theorem skin_tube : skin ⊆ Tube := fun _ m => le_of_eq m
theorem open_tube : OpenTube ⊆ Tube := fun p m => (show ‖p.2‖ < 1 from m).le
theorem flank_cube : flank ⊆ cube := by
  rintro x ⟨m,e⟩
  exact cube_iff.mpr (le_antisymm (by simpa using m)
    (e.symm.trans_le (norm_snd_le x)))

theorem sides : skin = east '' flank ∪ west '' flank := by
  refine Subset.antisymm ?_ (union_subset
    (image_subset_iff.mpr fun _ h => h.2) (image_subset_iff.mpr fun _ h => h.2))
  intro p k
  rcases halves p (skin_tube k) with ⟨x,m,rfl⟩|⟨x,m,rfl⟩
  · exact Or.inl ⟨x,⟨m,k⟩,rfl⟩
  exact Or.inr ⟨x,⟨m,k⟩,rfl⟩

theorem Fill.image_cube (t : Split A L P) (q : Fill H F L) : F '' cube = A := by
  have j : box \ Banks.core = cube := by
    ext x; simp [box,Banks.core,cube,le_antisymm_iff]
  have g : closure L \ L = A := by
    rw [t.left.edge,union_sdiff_left,sdiff_eq_self_iff_disjoint.mpr t.miss]
  rw [← j,← g,← q.full.image,← q.inside.image]
  rw [q.full.inj.image_sdiff,inter_eq_self_of_subset_right ball_subset_closedBall]

theorem Fill.rim (t : Split A L P) (q : Fill H F L) (n : |s| = 1)
    (a : ∀ z ∈ slab, F (1,z) = place H (d z)) (b : ∀ z ∈ slab, F (-1,z) = place H (e (mirror s z))) :
    F '' flank = A \ (place H '' face d ∪ place H '' face e) := by
  rw [← q.image_cube t]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,i,rfl⟩
    refine ⟨mem_image_of_mem _ (flank_cube i),?_⟩
    rintro (⟨_,⟨y,h,rfl⟩,j⟩|⟨_,⟨y,h,rfl⟩,j⟩)
    · have t := q.full.inj (cube_box (top_mem (inner_slab h))) i.1 ((a _ (inner_slab h)).trans j)
      exact (inner_iff.mp h).ne (show ‖((1,y):R3).2‖ = 1 by rw [t]; exact i.2)
    have l : mirror s y ∈ slab := (mirror_norm n _).trans_le (inner_slab h)
    have t := q.full.inj (cube_box (bottom_mem l)) i.1 (by rw [b _ l,mirror_eq n]; exact j)
    have u := i.2
    rw [← t,mirror_norm n] at u
    exact (inner_iff.mp h).ne u
  rintro _ ⟨⟨x,m,rfl⟩,j⟩
  have h := cube_box m
  refine ⟨x,⟨h,?_⟩,rfl⟩
  by_contra n'
  have w := (box_iff.mp h).2
  have u : ‖x.2‖ < 1 := lt_of_le_of_ne w n'
  have first : |x.1| = 1 := by
    have e := cube_iff.mp m
    rw [Prod.norm_def,Real.norm_eq_abs] at e
    exact ((max_choice _ _).resolve_right (fun k => u.ne (k.symm.trans e))).symm.trans e
  apply j
  rcases (abs_eq one_pos.le).mp first with z|z
  · exact Or.inl ⟨_,⟨_,inner_iff.mpr u,rfl⟩,(a _ w).symm.trans (congrArg F (Prod.ext z.symm rfl))⟩
  exact Or.inr ⟨_,⟨_,inner_iff.mpr ((mirror_norm n _).trans_lt u),rfl⟩,
    (b _ w).symm.trans (congrArg F (Prod.ext z.symm rfl))⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeInside -/
section

/-! # The interior and the two complementary bands of the tube wall -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b v t l r : ℝ} {I O L P : Set Sphere}
  {M N : Set R3} {d e : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}
variable {X : Set R3} {p : Domain}

abbrev ends (H : Space ≃ₜ R3) (d e : Plane → R3) :=
  place H '' face d ∪ place H '' face e

theorem Trim.east_wall (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    (R ∘ east) '' flank = surface (reduced H d e M) \ ends H d e :=
  c.parts.first.rim q.small.split c.parts.sign (fun _ h => (c.parts.start _ h).1)
    (fun _ h => (c.parts.finish _ h).1)

theorem Trim.west_wall (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    (R ∘ west) '' flank = surface S \ ends H d e :=
  c.parts.second.rim q.old.split.swap c.parts.sign (fun _ h => (c.parts.start _ h).2)
    (fun _ h => (c.parts.finish _ h).2)

theorem Trim.touch (q : Trim K H S I O L P a b d e M) {x : Sphere} (h : x ∈ ends H d e) :
    x ∈ surface S ∩ surface (reduced H d e M) ∧ closure L ∪ closure O ∈ 𝓝 x := by
  obtain ⟨N,p,_⟩ := q.outer
  have t : x ∈ pane H d ∪ pane H e := h.imp (fun i => image_mono (face_sub _) i)
    (fun i => image_mono (face_sub _) i)
  have m := q.on_surface t
  have n := (q.rim.symm.subset t).1
  have v : ∀ᶠ y in 𝓝 x, y ∈ surface S ↔ y ∈ surface (reduced H d e M) := by
    rw [← place_image H,reduced,placed]
    have j {x : R3} (w : SameAt (H '' S) (shell d e M) x) :
        ∀ᶠ y in 𝓝 (place H x), y ∈ place H '' (H '' S) ↔ y ∈ place H '' shell d e M := by
      filter_upwards [(place_open H).isOpenMap.image_mem_nhds
        (show {y | y ∈ H '' S ↔ y ∈ shell d e M} ∈ 𝓝 x from w)] with y l
      obtain ⟨z,r,rfl⟩ := l
      rwa [(place_inj H).mem_set_image,(place_inj H).mem_set_image]
    rcases h with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
    · exact j ((p.at_mark k).trans (q.cut.new.at_mark k).symm)
    exact j ((p.swap.at_mark k).trans (q.cut.new.swap.at_mark k).symm)
  refine ⟨⟨m,n⟩,?_⟩
  filter_upwards [q.old.split.germ q.small.split q.guard m v] with y i
  by_cases t : y ∈ I
  · exact Or.inl (subset_closure (i t))
  exact Or.inr (q.old.split.swap.opposite.symm.subset t)

theorem Trim.wall (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    R '' skin = (surface (reduced H d e M) ∪ surface S) \ ends H d e := by
  rw [sides,image_union,← image_comp,← image_comp,q.east_wall c,q.west_wall c,union_sdiff_distrib]

theorem image_inner {X : Type} {F : Domain → X} (p : InjOn F Tube) :
    F '' OpenTube = F '' Tube \ F '' skin := by
  have r : Tube \ skin = OpenTube := by
    ext x; exact (lt_iff_le_and_ne (a := ‖x.2‖) (b := 1)).symm
  rw [← r,p.image_sdiff,inter_eq_self_of_subset_right skin_tube]

theorem Trim.opened (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    IsOpen (R '' OpenTube) := by
  rw [image_inner c.fit.inj,c.fit.image]
  have t := (skin_compact.image_of_continuousOn (c.fit.cont.mono skin_tube)).isClosed
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨m,n⟩
  apply inter_mem _ (t.isOpen_compl.mem_nhds n)
  by_cases v : x ∈ ends H d e
  · exact (q.touch v).2
  rw [q.wall c] at n
  rcases m with a|a
  · have k := (q.small.split.left.edge.subset a).resolve_right (fun t => n ⟨Or.inl t,v⟩)
    exact mem_of_superset (q.small.split.left.opened.mem_nhds k) (subset_closure.trans subset_union_left)
  have k := (q.old.split.right.edge.subset a).resolve_right (fun t => n ⟨Or.inr t,v⟩)
  exact mem_of_superset (q.old.split.right.opened.mem_nhds k) (subset_closure.trans subset_union_right)

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeAffine -/
section

/-! # Moving the entire compact tube into affine space -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}
variable {p : Domain}

theorem Trim.outside (q : Trim K H S I O L P a b d e M) :
    ∃ x, place H x ∉ closure L ∪ closure O := by
  obtain ⟨N,p,_,_⟩ := q.outer
  have t : ∃ x ∈ H '' S, x ∉ panel d ∪ panel e := by
    by_contra! w
    obtain ⟨y,a,b⟩ := isPreconnected_closed_iff.mp p.round.connected (panel d) (panel e)
      p.left.compact.isClosed p.right.compact.isClosed (fun _ h => w _ h)
      ⟨_,q.cut.old.first.sheet,face_sub _ q.cut.start⟩
      ⟨_,q.cut.old.last.sheet,face_sub _ q.cut.finish⟩
    exact disjoint_left.mp p.sep b.1 b.2
  obtain ⟨x,i,j⟩ := t
  have m : place H x ∈ surface S := by rw [← place_image H]; exact mem_image_of_mem _ i
  have n : place H x ∉ closure L := fun h =>
    j ((place_inj H).mem_set_image.mp (show place H x ∈ place H '' (panel d ∪ panel e) by
      rw [image_union]; exact q.meet.subset ⟨h,q.old.split.right.limit m⟩))
  obtain ⟨y,⟨a,b⟩,k⟩ := q.old.split.left.meet m (inter_mem
    ((place_open H).isOpen_range.mem_nhds (mem_range_self x)) (isClosed_closure.isOpen_compl.mem_nhds n))
  obtain ⟨z,rfl⟩ := a
  exact ⟨z,not_or.mpr ⟨b,fun t => q.old.split.swap.opposite.subset t k⟩⟩

structure InSpace (R : Domain → Sphere) (E : Sphere ≃ₜ World) (F : Domain → R3) : Prop where
  agrees : ∀ p ∈ Tube, E (R p) = ↑(F p)
  eastForm : Form flank (F ∘ east)
  westForm : Form flank (F ∘ west)

theorem Trim.affine (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    ∃ E F, InSpace R E F := by
  obtain ⟨x,n⟩ := q.outside
  have k := q.cut.new.round.compact.union q.cut.old.round.compact
  have u : x ∉ shell d e M ∪ H '' S := by
    rintro (m|m)
    · exact n (Or.inl (q.limit m))
    exact n (Or.inr (q.old.split.right.limit (by rw [← place_image H]; exact mem_image_of_mem _ m)))
  obtain ⟨J,g,t,p,w⟩ := Turnover.move k u
  let E := H.onePointCongr.trans J
  have h : E (place H x) = ∞ := by
    change J ↑(H (H.symm x)) = _
    rwa [H.apply_symm_apply]
  have j (y) (m : y ∈ shell d e M ∪ H '' S) : E (place H y) = ↑(g y) := by
    change J ↑(H (H.symm y)) = _
    rw [H.apply_symm_apply,w _ m]
  have v (u) (m : u ∈ Tube) : ∃ y : R3, E (R u) = ↑y := by
    have r : E (R u) ∈ range (OnePoint.some : R3 → World) := by
      rw [← OnePoint.compl_infty,mem_compl_iff,mem_singleton_iff,← h]
      exact fun l => n (E.injective l ▸ c.fit.maps m)
    exact r.imp fun _ l => l.symm
  choose! F a using v
  have b (u) (m : u ∈ skin) (y) (l : R u = place H y) : F u = g y := by
    have z : R u ∈ surface (reduced H d e M) ∪ surface S :=
      ((q.wall c).subset (mem_image_of_mem R m)).1
    rw [l,reduced,placed,← place_image H,← image_union] at z
    apply OnePoint.coe_injective
    rw [← a _ (skin_tube m),l,j _ ((place_inj H).mem_set_image.mp z)]
  obtain ⟨f,b₁,u₁⟩ := c.parts.first.formulas
  obtain ⟨f',b₂,u₂⟩ := c.parts.second.formulas
  exact ⟨E,F,a,((p.comp b₁ (mapsTo_univ _ _)).mono flank_cube).congr
    (fun _ m => (b _ m.2 _ (u₁ (flank_cube m))).symm),
    ((p.comp b₂ (mapsTo_univ _ _)).mono flank_cube).congr
      (fun _ m => (b _ m.2 _ (u₂ (flank_cube m))).symm)⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.WallChart -/
section

/-! # The piecewise affine data needed on the boundary of a carrier
The auxiliary map in Wall can be arbitrary on the open tube. Only its
values at transverse norm one are used. In particular it need not be an
embedding, continuous, or a parametrization of the interior. -/
namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section
variable {F G : Domain → R3} {m : ℤ}

def Wall (F : Domain → R3) : Prop :=
  ∃ G : Domain → R3, ChartFormulas G ∧ ∀ s y, ‖y‖ = 1 → F (s,y) = G (s,y)

open Tame.Poly Tame.Subdivision in
theorem Wall.wrap (w : Wall F) : Tame.Subdivision.WrapPL F := by
  obtain ⟨G,pl,eq⟩ := w
  have pull {g : Domain → ℝ} (h : ChartCoordinate g) :
      Form strip (fun z => g (modOne z.1,z.2)) := by
    obtain ⟨ι,fin,c,l,a,b,q⟩ := h
    have t := Writes.ident strip id
    exact Writes.select (fun i z => c i + l i * z.1 + a i * z.2.1 + b i * z.2.2)
      (fun i => (((Writes.const _ id _).add (t.fst.mul _)).add (t.snd.fst.mul _)).add (t.snd.snd.mul _))
      (fun z hz => q _ hz.1.1 hz.1.2 _ (rim_subset_slab hz.2))
  refine ((pull pl.1).prod ((pull pl.2.1).prod (pull pl.2.2))).congr ?_
  rintro ⟨t,y⟩ ⟨_,s,m⟩
  exact (eq _ _ (m ▸ rim_norm s)).symm

theorem Wall.planes (w : Wall F) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ x ∈ F '' Tube, x ∉ F '' OpenTube →
      ∃ p ∈ S, p.eval x = 0 := by
  obtain ⟨S,fin,h⟩ := rim_planes w.wrap
  refine ⟨S,fin,?_⟩
  rintro _ ⟨⟨s,y⟩,hy,rfl⟩ no
  have one : ‖y‖ = 1 := le_antisymm hy (le_of_not_gt fun lt => no ⟨(s,y),lt,rfl⟩)
  exact h s y one

theorem Wall.boundary (w : Wall F) (m : ℤ) :
    ∃ g : Plane → R3, Tame.Poly.Form (range rim) g ∧ ∀ s, g (rim s) = slope F m s := by
  exact rim_slope w.wrap m

theorem Wall.polygon (w : Wall F) (cf : Continuous F) (m : ℤ) :
    Polygonal (range (slope F m)) := by
  obtain ⟨g,l,b⟩ := w.boundary m
  have e : g ∘ rim = slope F m := funext b
  rw [← e]
  apply rim_polygon l
  rw [e]
  exact cf.comp (continuous_id.prodMk (rim_cont.comp (continuous_const_smul m)))

end
end WeakSakuma
end

/-! ## Intrexagon.TubeWall -/
section

/-! # The affine wall meets the hypotheses of the exterior disk theorem -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F : Domain → R3} {x y : R3} {u z : Plane}
  {t : T} {a b r : ℝ}

theorem InSpace.wrap (p : InSpace R E F) : WrapPL F := by
  let A := Icc (0:ℝ) (1/2) ×ˢ Poly.edge
  let B := Icc (1/2:ℝ) 1 ×ˢ Poly.edge
  let l (x : R3) : R3 := (1 - 4*x.1,x.2)
  let r (x : R3) : R3 := (4*x.1-3,x.2)
  have m : MapsTo l A flank := by
    rintro x ⟨⟨a,b⟩,h⟩
    exact ⟨box_iff.mpr ⟨east_bounds a b,rim_subset_slab h⟩,edge_iff.mp h⟩
  have n : MapsTo r B flank := by
    rintro x ⟨⟨a,b⟩,h⟩
    exact ⟨box_iff.mpr ⟨west_bounds a b,rim_subset_slab h⟩,edge_iff.mp h⟩
  have w := Writes.ident (univ : Set R3) id
  have g : Form univ l := ((Writes.const _ id _).sub (w.fst.mul 4)).prod w.snd
  have h : Form univ r := ((w.fst.mul 4).sub (Writes.const _ id _)).prod w.snd
  have e : Form A (F ∘ Turn.wrap) := (p.eastForm.comp (g.mono (subset_univ _)) m).congr (by
    intro x _; exact congrArg F (east_back x.1 x.2))
  have f : Form B (F ∘ Turn.wrap) := (p.westForm.comp (h.mono (subset_univ _)) n).congr (by
    intro x _; exact congrArg F (west_back x.1 x.2))
  apply (e.join f).mono
  rintro x ⟨⟨a,b⟩,h⟩
  exact (le_total x.1 (1/2)).imp (fun t => ⟨⟨a,t⟩,h⟩) (fun t => ⟨⟨t,b⟩,h⟩)

theorem chart_coord {g : Domain → ℝ} (p : Form (Icc (0:ℝ) 1 ×ˢ slab) (g ∘ Turn.wrap)) :
    ChartCoordinate g := by
  obtain ⟨A,a,t⟩ := p
  have := a.fintype
  refine ⟨A,inferInstance,fun r => r.val 0,fun r => r.val.linear (1,0),
    fun r => r.val.linear (0,1,0),fun r => r.val.linear (0,0,1),?_⟩
  intro x l r y m
  obtain ⟨b,j,e⟩ := t (x,y) ⟨⟨l,r⟩,m⟩
  refine ⟨⟨b,j⟩,?_⟩
  change (g ∘ Turn.wrap) (x,y) = b 0 + b.linear (1,0)*x + b.linear (0,1,0)*y.1 + b.linear (0,0,1)*y.2
  rw [e,id_eq,show b (x,y) = b.linear (x,y) + b 0 from congrFun b.decomp _]
  have k : (x,y) = x • ((1,0):R3) + y.1 • ((0,1,0):R3) + y.2 • ((0,0,1):R3) := by ext <;> simp
  rw [k,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem WrapPL.wall (p : WrapPL F) : Wall F := by
  classical
  let g (u : Domain) := if u ∈ skin then F u else (0:R3)
  have h : Form (Icc (0:ℝ) 1 ×ˢ slab) (g ∘ Turn.wrap) := by
    have m : Form strip (g ∘ Turn.wrap) := (show Form strip (F ∘ Turn.wrap) from p).congr
      (fun _ i => (ite_eq_left (show Turn.wrap _ ∈ skin from edge_iff.mp i.2)).symm)
    let B := (Icc (0:ℝ) 1 ×ˢ slab) \ strip
    have n : Form B (g ∘ Turn.wrap) := (Writes.const _ id 0).congr (by
      intro x i
      exact (ite_eq_right (show Turn.wrap x ∉ skin from fun t => i.2 ⟨i.1.1,edge_iff.mpr t⟩)).symm)
    exact (m.join n).mono (fun x i => or_iff_not_imp_left.mpr fun j => ⟨i,j⟩)
  exact ⟨g,⟨chart_coord h.fst,chart_coord h.snd.fst,chart_coord h.snd.snd⟩,
    fun t z i => (ite_eq_left (show (t,z) ∈ skin from i)).symm⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.LocalFlat -/
section

/-! # A PL disk furnishing a relative neighborhood gives a flat chart -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {E : Sphere ≃ₜ World} {S : Set R3} {x y : R3} {u v z : Plane} {t : T} {a b r : ℝ}
open Tame.Cut
variable {D : Set Plane} {d : Plane → R3}

theorem flat_patch (p : Form D d) (c : ContinuousOn d D) (i : InjOn d D) (k : IsCompact D)
    (j : D ∈ 𝓝 0) (l : d '' D ⊆ S) (r : d '' D ∈ 𝓝[S] x) (e : d 0 = x) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane S E x := by
  have A := (Fit.inclusion c i).inverse k
  have surf : Surface (d '' D) :=
    fun _ _ => ⟨_,_,self_mem_nhdsWithin,A.cont,A.inj⟩
  obtain ⟨E,b,z,t⟩ := surf.pl_chart p c i j (fun _ h => mem_image_of_mem _ h) e
  refine ⟨E,b,z,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp r,t] with y h a
  exact (Iff.intro h (@l y)).trans a

theorem local_disk (p : Disk d) (v : u ∈ Poly.inner) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E (d u) = 0 ∧ Sides.LocalPlane (panel d) E (d u) := by
  let D := (fun x => x+u) ⁻¹' slab
  have m : MapsTo (fun x => x+u) D slab := fun _ h => h
  have k : IsCompact D := (Homeomorph.addRight u).isCompact_preimage.mpr slab_compact
  apply flat_patch (d := fun x => d (x+u)) (p.pl.comp ((Writes.ident D id).add (Writes.const D id _)) m)
    (p.cont.comp (continuous_id.add continuous_const).continuousOn m)
    (p.inj.comp (fun _ _ _ _ e => add_right_cancel e) m) k _ _ _ (by simp)
  · exact (Homeomorph.addRight u).continuous.continuousAt.preimage_mem_nhds
      (by simpa using slab_nhds v)
  · exact image_subset_iff.mpr fun _ i => mem_image_of_mem _ (m i)
  apply mem_of_superset self_mem_nhdsWithin
  rintro _ ⟨y,h,rfl⟩
  exact ⟨y-u,show y-u+u ∈ slab by simpa,by simp⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeFlat -/
section

/-! # Flatness of the embedded wall in affine coordinates -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F : Domain → R3} {S : Set R3} {x y : R3}
  {u v z : Plane} {s t : T} {a b r : ℝ}

structure Lining (F : Domain → R3) : Prop where
  cont : ContinuousOn F Tube
  inj : InjOn F Tube
  opened : IsOpen (F '' OpenTube)
  pl : WrapPL F

theorem InSpace.lining {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {I O L P : Set Sphere}
    {d e : Plane → R3} {M : Set R3} (p : InSpace R E F)
    (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e r) : Lining F := by
  have w : EqOn (E ∘ R) (OnePoint.some ∘ F) Tube := fun _ h => p.agrees _ h
  refine ⟨OnePoint.isOpenEmbedding_coe.toIsInducing.continuousOn_iff.mpr
    ((E.continuous.comp_continuousOn c.fit.cont).congr w.symm),?_,?_,p.wrap⟩
  · exact fun x i y j h => c.fit.inj i j (E.injective (by rw [p.agrees _ i,p.agrees _ j,h]))
  rw [OnePoint.isOpenEmbedding_coe.isOpen_iff_image_isOpen, ← image_comp,
    ← (w.mono open_tube).image_eq, image_comp]
  exact E.isOpenMap _ (q.opened c)

theorem angles_range : range (angles F) = F '' skin := by
  refine Subset.antisymm (range_subset_iff.mpr fun x => mem_image_of_mem F
    (show (x.1,rim x.2) ∈ skin from rim_norm _)) ?_
  rintro _ ⟨⟨s,z⟩,h,rfl⟩
  obtain ⟨t,rfl⟩ := edge_iff.mpr (show ‖z‖ = 1 from h)
  exact ⟨(s,t),rfl⟩

theorem Lining.param (p : Lining F) : IsClosedEmbedding (angles F) := by
  have c : Continuous (angles F) := p.cont.comp_continuous
    (continuous_fst.prodMk (rim_cont.comp continuous_snd)) (fun x => (rim_norm x.2).le)
  apply c.isClosedEmbedding
  intro x y e
  have h : (x.1,rim x.2) = (y.1,rim y.2) := p.inj (rim_norm _).le (rim_norm _).le e
  exact Prod.ext (congrArg (Prod.fst : Domain → T) h) (rim_inj (congrArg Prod.snd h))

abbrev window := closedBall (0:Plane) (1/4)
def liftAt (z u : Plane) := (modOne (z.1+u.1),modOne (z.2+u.2))

theorem window_inj (z) : InjOn (liftAt z) window := by
  have m {a : ℝ} (l : ‖a‖ ≤ 1/4) : a ∈ Ico (-(1/2):ℝ) (-(1/2)+1) := by
    rw [neg_add_eq_sub,sub_half]
    exact Ioo_subset_Ico_self (abs_lt.mp ((Real.norm_eq_abs a ▸ l).trans_lt
      (by norm_num : (1:ℝ)/4 < 1/2)))
  have inj {a b c : ℝ} (u : ‖a‖ ≤ 1/4) (v : ‖b‖ ≤ 1/4) (e : modOne (c+a) = modOne (c+b)) :
      a = b := by
    rw [modOne_add,modOne_add] at e
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (m u) (m v)).mp (add_left_cancel e)
  intro u i v j e
  have a : ‖u‖ ≤ 1/4 := by simpa using i
  have b : ‖v‖ ≤ 1/4 := by simpa using j
  exact Prod.ext
    (inj ((norm_fst_le _).trans a) ((norm_fst_le _).trans b) (Prod.mk.inj e).1)
    (inj ((norm_snd_le _).trans a) ((norm_snd_le _).trans b) (Prod.mk.inj e).2)

theorem Lining.chart (p : Lining F) (i : x ∈ F '' skin) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane (F '' skin) E x := by
  rw [← angles_range] at i ⊢
  obtain ⟨⟨s,t⟩,rfl⟩ := i
  obtain ⟨a,rfl⟩ := (show Surjective modOne from QuotientAddGroup.mk_surjective) s
  obtain ⟨b,rfl⟩ := (show Surjective modOne from QuotientAddGroup.mk_surjective) t
  let z := (a,b)
  have op : IsOpenMap modOne := (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap
  have o : IsOpenMap (liftAt z) := (op.prodMap op).comp (Homeomorph.addLeft z).isOpenMap
  have h : Continuous (liftAt z) := (modOne_cont.prodMap modOne_cont).comp (Homeomorph.addLeft z).continuous
  have n : window ∈ 𝓝 0 := closedBall_mem_nhds _ (by norm_num)
  have e : liftAt z 0 = (modOne a,modOne b) := by simp [liftAt,z]
  have m := Writes.ident window id
  have c := p.param
  refine flat_patch (D:=window) (d:=angles F ∘ liftAt z)
    (p.pl.angle ((Writes.const _ id a).add m.fst) ((Writes.const _ id b).add m.snd)
      (isCompact_closedBall _ _))
    (c.continuous.comp h).continuousOn
    (c.injective.injOn.comp (window_inj z) (mapsTo_univ _ _))
    (isCompact_closedBall _ _) n (image_subset_iff.mpr fun _ _ => mem_range_self _) ?_
    (congrArg _ e)
  rw [image_comp,← e]
  exact c.toIsInducing.image_mem_nhdsWithin (o.image_mem_nhds n)

theorem Lining.flat (p : Lining F) : Sides.Flat (F '' skin) Plane := by
  intro x m
  obtain ⟨E,_,_,h⟩ := p.chart m
  exact ⟨E,h⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.BankConnected -/
section

/-! # A connected boundary with local one-sided access -/
namespace Tame.Banks
open Set Function Topology Filter Metric Sides
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S U V A B W : Set X} {x : X} {f : X → ℝ}

theorem boundary_meet [PreconnectedSpace X] (o : IsOpen U) (e : closure U = U ∪ S)
    (m : Disjoint U S) (n : S.Nonempty) (a : IsOpen A) (b : IsOpen B)
    (c : U ⊆ A ∪ B) (d : U ∩ (A ∩ B) = ∅) (w : (U ∩ A).Nonempty) :
    (S ∩ closure (U ∩ A)).Nonempty := by
  by_contra j
  have k : IsClosed (U ∩ A) := isClosed_of_closure_subset (by
    intro y i
    have u := (e.subset (closure_mono inter_subset_left i)).resolve_right fun h => j ⟨y,h,i⟩
    refine ⟨u,(c u).resolve_right ?_⟩
    intro t
    obtain ⟨z,l,h,g⟩ := mem_closure_iff_nhds.mp i _ (b.mem_nhds t)
    exact notMem_empty _ (d.subset ⟨h,g,l⟩))
  obtain ⟨y,i⟩ := n
  have r : IsClopen (U ∩ A) := ⟨k,o.inter a⟩
  exact disjoint_right.mp m i (show y ∈ U ∩ A by rw [r.eq_univ w]; trivial).1

theorem connected_of_near [PreconnectedSpace X] (s : IsConnected S)
    (o : IsOpen U) (e : closure U = U ∪ S) (m : Disjoint U S)
    (l : ∀ x ∈ S, LocalSide U x) : IsPreconnected U := by
  intro A B a b c h j
  by_contra k
  have d : U ∩ (A ∩ B) = ∅ := not_nonempty_iff_eq_empty.mp k
  have i := boundary_meet o e m s.1 a b c d h
  have r := boundary_meet o e m s.1 b a (c.trans (union_comm A B).subset)
    (by rw [inter_comm B,d]) j
  have u : S ⊆ closure (U ∩ A) ∪ closure (U ∩ B) := by
    rw [← closure_union, ← inter_union_distrib_left,inter_eq_self_of_subset_left c,e]
    exact subset_union_right
  obtain ⟨z,t,g,w⟩ := isPreconnected_closed_iff.mp s.2 _ _
    isClosed_closure isClosed_closure u i r
  obtain ⟨D,y,p,q⟩ := l z t _ univ_mem
  obtain ⟨M,n,v⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp q
  obtain ⟨x,i₁,j₁,h₁⟩ := mem_closure_iff_nhds.mp g _ n
  obtain ⟨y',i₂,j₂,h₂⟩ := mem_closure_iff_nhds.mp w _ n
  obtain ⟨_,f,o⟩ := p A B a b (fun _ i => c (y i).2) ⟨x,v ⟨i₁,j₁⟩,h₁⟩ ⟨y',v ⟨i₂,j₂⟩,h₂⟩
  exact k ⟨_,(y f).2,o⟩

theorem local_positive (s : ∀ x, Signed S f x) (t : Two S x) (i : x ∈ S) :
    LocalSide {x | 0 < f x} x := by
  intro D m
  obtain ⟨L,h,R,k,a,b,q⟩ := t D m
  have j {V : Set X} (c : IsPreconnected V) (r : V ⊆ D \ S) :
      ∀ x ∈ V, ∀ y ∈ V, f x = f y :=
    fun _ l _ n => Signed.constant c r (fun z _ => s z) l n
  obtain ⟨_,v,w⟩ := (s x).1 i
  obtain ⟨y,p,l⟩ := (v.and_eventually q).exists
  obtain ⟨z,r,n⟩ := (w.and_eventually q).exists
  have g : ∀ᶠ y in 𝓝[{x | 0 < f x}] x, y ∈ L ∪ R := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds q,self_mem_nhdsWithin] with u y h
    exact y (fun m => (show 0 < f u from h).ne' ((s u).1 m).1)
  rcases two_values (j a h) (j b k)
      ⟨y,l (fun m => by linarith [((s y).1 m).1]),p⟩
      ⟨z,n (fun m => by linarith [((s z).1 m).1]),r⟩ with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨L,fun w m => ⟨(h m).1,show 0 < f w by rw [u m]; exact one_pos⟩,a,?_⟩
    filter_upwards [g,self_mem_nhdsWithin] with w t m
    exact t.resolve_right (fun j => by have : 0 < f w := m; rw [v j] at this; norm_num at this)
  refine ⟨R,fun w m => ⟨(k m).1,show 0 < f w by rw [v m]; exact one_pos⟩,b,?_⟩
  filter_upwards [g,self_mem_nhdsWithin] with w t m
  exact t.resolve_left (fun j => by have : 0 < f w := m; rw [u j] at this; norm_num at this)

end
end Tame.Banks
end

/-! ## Intrexagon.BankOrient -/
section

/-! # A locally flat separating surface and the sides of its complement -/
namespace Tame.Banks
open Set Function Topology Filter Metric Sides
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S U V A B W : Set X} {x : X} {f : X → ℝ}
variable [PreconnectedSpace X]

theorem positive (c : IsConnected S) (s : ∀ x, Signed S f x) (t : ∀ x ∈ S, Two S x) :
    Bank S {x | 0 < f x} := by
  have o := Coat.opens s
  have e : closure {x | 0 < f x} = {x | 0 < f x} ∪ S := by
    refine Subset.antisymm ?_ (union_subset subset_closure ?_)
    · intro x m
      refine or_iff_not_imp_right.mpr fun n => ?_
      obtain ⟨y,p,q⟩ := mem_closure_iff_nhds.mp m _ ((s x).2 n).2
      exact show 0 < f x by rw [← p]; exact q
    intro x m
    apply mem_closure_iff_nhds.mpr
    intro D h
    obtain ⟨y,u,v⟩ := (((s x).1 m).2.1.and_eventually (eventually_mem_set.mpr h)).exists
    exact ⟨y,v,show 0 < f y by rw [u]; exact one_pos⟩
  have a : Disjoint {x | 0 < f x} S :=
    disjoint_left.mpr (fun y m n => (show 0 < f y from m).ne' ((s y).1 n).1)
  have l := fun x m => local_positive s (t x m) m
  exact ⟨o,connected_of_near c o e a l,e,l⟩

theorem separate (c : IsConnected S) (s : ∀ x, Signed S f x) (t : ∀ x ∈ S, Two S x) :
    Split S {x | 0 < f x} {x | f x < 0} := by
  have n := positive c (fun x => (s x).neg) t
  simp only [Pi.neg_apply,neg_pos] at n
  refine ⟨positive c s t,n,disjoint_left.mpr (fun x i j => lt_asymm (show 0 < f x from i) j),?_⟩
  ext x
  simp only [mem_compl_iff,mem_union,mem_ofPred_eq]
  constructor
  · intro h
    exact (lt_or_gt_of_ne ((s x).out h)).symm
  intro h m
  rw [((s x).1 m).1] at h
  exact h.elim (lt_irrefl _) (lt_irrefl _)

omit [PreconnectedSpace X] in
theorem Split.recognize (p : Split S A B) (o : IsOpen U) (c : IsPreconnected U)
    (e : closure U = U ∪ S) (n : Disjoint U S) (i : (U ∩ A).Nonempty) : A = U := by
  obtain ⟨x,u,v⟩ := i
  refine Subset.antisymm (Poly.fills p.left.connected ⟨x,v,u⟩ ?_
    (fun _ m => mem_nhdsWithin_of_mem_nhds (o.mem_nhds m.2))) (p.fills c n ⟨x,u,v⟩)
  exact fun _ m => (e.subset m.1).resolve_right (disjoint_left.mp p.miss m.2)

omit [PreconnectedSpace X] in
theorem Split.choose_side (p : Split S A B) (o : IsOpen U) (c : IsConnected U)
    (e : closure U = U ∪ S) (n : Disjoint U S) : Split S U (closure U)ᶜ := by
  obtain ⟨x,u⟩ := c.1
  rcases p.out (disjoint_left.mp n u) with i|i
  · have a := p.recognize o c.2 e n ⟨x,u,i⟩
    subst A
    rwa [p.opposite,compl_compl]
  have b := p.swap.recognize o c.2 e n ⟨x,u,i⟩
  subst B
  rw [p.swap.opposite,compl_compl]
  exact p.swap

end
end Tame.Banks
end

/-! ## Intrexagon.TubeBanks -/
section

/-! # Identifying the interior side of the embedded wall -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x : R3} {s t : T} {a b : ℝ}
open Banks

theorem core_prod : OpenTube = (univ : Set T) ×ˢ Poly.inner := by
  ext p; simp [OpenTube]

theorem core_closure : closure OpenTube = Tube := by
  rw [core_prod,closure_prod_eq,closure_univ,Poly.inner,closure_ball _ one_ne_zero]
  ext p; simp [Tube]

theorem core_connected : IsConnected OpenTube := by
  refine ⟨⟨(0,0),by simp [OpenTube]⟩,?_⟩
  rw [core_prod]
  exact isPreconnected_univ.prod (convex_ball _ _).isPreconnected

theorem tube_union : OpenTube ∪ skin = Tube := by
  ext x; exact (le_iff_lt_or_eq (a:=‖x.2‖) (b:=1)).symm

theorem Lining.closure_eq (p : Lining F) : closure (F '' OpenTube) = F '' Tube := by
  refine Subset.antisymm (closure_minimal (image_mono open_tube)
    (compact_tube.image_of_continuousOn p.cont).isClosed) ?_
  have h := p.cont
  rw [← core_closure] at h ⊢
  exact h.image_closure

theorem Lining.split (p : Lining F) : Split (F '' skin) (F '' OpenTube) (F '' Tube)ᶜ := by
  have c : IsConnected (F '' skin) := by
    rw [← angles_range]
    exact isConnected_range p.param.continuous
  have q := p.flat.separating (skin_compact.image_of_continuousOn (p.cont.mono skin_tube)).isClosed
  obtain ⟨f,j⟩ := q.global
  have t := Banks.separate c j q.two
  have n : Disjoint (F '' OpenTube) (F '' skin) := by
    rw [disjoint_iff_inter_eq_empty, ← p.inj.image_inter open_tube skin_tube]
    exact image_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr
      fun _ i k => (show ‖_‖ < 1 from i).ne k))
  rw [← p.closure_eq]
  exact t.choose_side p.opened (core_connected.image _ (p.cont.mono open_tube))
    (by rw [p.closure_eq,← image_union,tube_union]) n

theorem Lining.layer (p : Lining F) :
    ∃ f : R3 → ℝ, (∀ x, Sides.Signed (F '' skin) f x) ∧
    (∀ x, f x < 0 ↔ x ∈ F '' OpenTube) ∧ ∃ A : Coat.Layer f, Coat.Full A (angles F) := by
  obtain ⟨f,s,g,h⟩ := p.split.swap.sign
  refine ⟨f,s,?_,Coat.exist_full p.flat s p.param.continuous p.param.injective angles_range⟩
  intro x
  constructor
  · intro j
    have n : x ∉ F '' skin := fun m => j.ne ((s x).1 m).1
    exact (p.split.out n).resolve_right (fun k => by linarith [g _ k])
  intro m
  rw [h _ m]; norm_num

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeProject -/
section

/-! # Projecting from the outer part of the double tube to the wall -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {y : R3} {u z : Plane} {t : T} {a b r : ℝ}
variable {p q : Domain}

def azimuth (z : Plane) := invFun rim (‖z‖⁻¹ • z)

theorem azimuth_eq (m : 0 < ‖z‖) : rim (azimuth z) = ‖z‖⁻¹ • z :=
  invFun_eq ⟨angle z m,rim_angle z m⟩

theorem azimuth_unit (t) : azimuth (rim t) = t := by
  apply rim_inj
  rw [azimuth_eq (by simp),rim_norm,inv_one,one_smul]

theorem azimuth_step (t) (h : 0 < r) : azimuth (r • rim t) = t := by
  apply rim_inj
  have n : ‖r • rim t‖ = r := by rw [norm_smul_of_nonneg h.le,rim_norm,mul_one]
  rw [azimuth_eq (n.symm ▸ h),n,inv_smul_smul₀ h.ne']

theorem azimuth_cont : ContinuousOn azimuth {z : Plane | 0 < ‖z‖} := by
  apply (rim_cont.isClosedEmbedding rim_inj).toIsInducing.continuousOn_iff.mpr
  have h : ContinuousOn id {z : Plane | 0 < ‖z‖} := continuousOn_id
  exact ((h.norm.inv₀ fun z m => (show 0 < ‖z‖ from m).ne').smul h).congr (fun _ m => azimuth_eq m)

theorem azimuth_back (h : 0 < ‖z‖) : ‖z‖ • rim (azimuth z) = z := by
  rw [azimuth_eq h,smul_inv_smul₀ h.ne']

def coords (p : Domain) := (p.1,azimuth p.2)
abbrev jacket := {p : Domain | 1 ≤ ‖p.2‖}

theorem coords_cont : ContinuousOn coords jacket :=
  continuous_fst.continuousOn.prodMk
    (azimuth_cont.comp continuous_snd.continuousOn fun p m => show 0 < ‖p.2‖ from zero_lt_one.trans_le m)

theorem coords_unique (a : p ∈ jacket) (b : q ∈ jacket)
    (e : coords p = coords q) (n : ‖p.2‖ = ‖q.2‖) : p = q := by
  have t : azimuth p.2 = azimuth q.2 := congrArg Prod.snd e
  refine Prod.ext (congrArg (Prod.fst : T × T → T) e) ?_
  exact (azimuth_back (zero_lt_one.trans_le a)).symm.trans
    ((congrArg₂ (fun (d:ℝ) y => d • rim y) n t).trans (azimuth_back (zero_lt_one.trans_le b)))

def offset (p : Domain) := min (‖p.2‖ - 1) 1

theorem offset_mem (m : p ∈ jacket) : offset p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (sub_nonneg.mpr m) zero_le_one,min_le_right _ _⟩
theorem offset_eq (m : p ∈ DoubleTube) : offset p = ‖p.2‖ - 1 :=
  min_eq_left (by linarith [show ‖p.2‖ ≤ 2 from m])
theorem offset_lt (m : p ∈ jacket) (n : p ∈ OpenDouble) : offset p ∈ Ico (0:ℝ) 1 :=
  ⟨(offset_mem m).1,(min_le_left _ _).trans_lt (by linarith [show ‖p.2‖ < 2 from n])⟩

theorem realize (u : T × T) (i : a ∈ Ico (0:ℝ) 1) :
    ∃ p ∈ jacket, p ∈ OpenDouble ∧ coords p = u ∧ offset p = a := by
  have h : 0 < a+1 := by linarith [i.1]
  let p : Domain := (u.1,(a+1) • rim u.2)
  have e : ‖p.2‖ = a+1 := by dsimp [p]; rw [norm_smul_of_nonneg h.le,rim_norm,mul_one]
  exact ⟨p,show 1 ≤ ‖p.2‖ by rw [e]; linarith [i.1],
    show ‖p.2‖ < 2 by rw [e]; linarith [i.2],
    Prod.ext rfl (azimuth_step _ h),by rw [offset,e,add_sub_cancel_right,min_eq_left i.2.le]⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeExtend -/
section

/-! # Extending the parametrization into the exterior collar -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {E : Sphere ≃ₜ World} {F G : Domain → R3} {x y : R3} {u v z : Plane} {s t : T}
  {b r : ℝ}
variable {p q : Domain} {f : R3 → ℝ} {A : Coat.Layer f}

def layerMap (F : Domain → R3) (A : Coat.Layer f) (p : Domain) :=
  Coat.cut A (angles F) (coords p) (offset p)

def widen (F : Domain → R3) (A : Coat.Layer f) (p : Domain) :=
  if ‖p.2‖ ≤ 1 then F p else layerMap F A p

theorem layerMap_cont (k : Coat.Full A (angles F)) : ContinuousOn (layerMap F A) jacket := by
  have c := k.c.comp_continuousOn coords_cont
  have d : Continuous offset :=
    (continuous_snd.norm.sub continuous_const).min continuous_const
  exact A.c.comp (c.prodMk (d.continuousOn.mul (A.cd.comp_continuousOn c)))
    (fun _ m => k.data _ (offset_mem m))

theorem layerMap_agrees (k : Coat.Full A (angles F)) (h : ‖p.2‖ = 1) : layerMap F A p = F p := by
  have e : offset p = 0 := by simp [offset,h]
  rw [layerMap,e,k.start,angles,coords,azimuth_eq (h.symm ▸ zero_lt_one),h,inv_one,one_smul]

theorem widen_cont (t : Lining F) (k : Coat.Full A (angles F)) : Continuous (widen F A) :=
  continuous_if_le continuous_snd.norm continuous_const t.cont (layerMap_cont k)
    fun _ h => (layerMap_agrees k h).symm

theorem widen_agrees (F : Domain → R3) (A : Coat.Layer f) : EqOn (widen F A) F Tube :=
  fun _ m => ite_eq_left m

theorem widen_out (k : Coat.Full A (angles F)) (i : p ∈ jacket) :
    widen F A p = Coat.cut A (angles F) (coords p) (offset p) := by
  rcases (show 1 ≤ ‖p.2‖ from i).eq_or_lt with h|h
  · exact (widen_agrees F A h.ge).trans (layerMap_agrees k h.symm).symm
  exact ite_eq_right h.not_ge

theorem widen_inj (t : Lining F) (k : Coat.Full A (angles F))
    (b : ∀ x, f x < 0 ↔ x ∈ F '' OpenTube) : InjOn (widen F A) DoubleTube := by
  have n {x y : Domain} (h : x ∈ OpenTube) (j : y ∈ jacket) : widen F A x ≠ widen F A y := by
    intro l
    rw [widen_agrees F A (open_tube h),widen_out k j] at l
    have u := (b _).mpr (mem_image_of_mem F h)
    rw [l] at u
    exact u.not_ge (k.nonneg (offset_mem j))
  intro x i y j e
  rcases lt_or_ge ‖x.2‖ 1 with r|r <;> rcases lt_or_ge ‖y.2‖ 1 with s|s
  · rw [widen_agrees F A r.le,widen_agrees F A s.le] at e
    exact t.inj r.le s.le e
  · exact (n r s e).elim
  · exact (n s r e.symm).elim
  rw [widen_out k r,widen_out k s] at e
  obtain ⟨u,v⟩ := k.unique (offset_mem r) (offset_mem s) e
  rw [offset_eq i,offset_eq j] at v
  exact coords_unique r s u (sub_left_inj.mp v)

theorem widen_open (k : Coat.Full A (angles F))
    (b : ∀ x, f x < 0 ↔ x ∈ F '' OpenTube) (o : IsOpen (F '' OpenTube)) :
    IsOpen (widen F A '' OpenDouble) := by
  have e : widen F A '' OpenDouble = A.E.symm ⁻¹' (F '' OpenTube) := by
    ext x
    rw [mem_preimage,← b]
    constructor
    · rintro ⟨p,m,rfl⟩
      rcases lt_or_ge ‖p.2‖ 1 with h|h
      · rw [widen_agrees F A h.le]
        by_contra! l
        have q := A.keeps _ l
        rw [A.E.apply_symm_apply] at q
        exact q.not_gt ((b _).mpr (mem_image_of_mem _ h))
      rw [widen_out k h]
      exact k.inward (offset_lt h m)
    intro i
    rcases lt_or_ge (f x) 0 with r|r
    · obtain ⟨y,h,rfl⟩ := (b _).mp r
      exact ⟨y,show ‖y.2‖ < 2 by linarith [show ‖y.2‖ < 1 from h],widen_agrees F A (open_tube h)⟩
    obtain ⟨u,s,j,l⟩ := k.fills r i
    obtain ⟨p,r,m,z,t⟩ := realize u j
    exact ⟨p,m,by rw [widen_out k r,z,t,l]⟩
  rw [e]
  exact o.preimage A.E.symm.continuous

theorem Lining.extension (t : Lining F) : ∃ G, Continuous G ∧ InjOn G DoubleTube ∧
    IsOpen (G '' OpenDouble) ∧ EqOn G F Tube ∧ Wall G := by
  obtain ⟨f,_,b,A,k⟩ := t.layer
  have e := widen_agrees F A
  obtain ⟨g,p,j⟩ := t.pl.wall
  exact ⟨_,widen_cont t k,widen_inj t k b,widen_open k b t.opened,e,g,p,
    fun s z h => (e (skin_tube h)).trans (j s z h)⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.PushExterior -/
section

/-!
# Moving a closed set to the exterior of a winding-one tube

Only the set under consideration has to miss the original curve.
In particular we can take the compact trace of a null-homotopy.
-/

namespace Tame.Turn
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {F : Domain → X}
    {D : Set X}

/-- Inverse tube coordinates on the closed tube. -/
theorem decode (cf : Continuous F) (hi : InjOn F Tube) :
    ∃ J : X → Domain, ContinuousOn J (F '' Tube) ∧ (∀ x, J x ∈ Tube) ∧
      (∀ p ∈ Tube, J (F p) = p) ∧ (∀ x ∈ F '' Tube, F (J x) = x) := by
  let : CompactSpace Tube := isCompact_iff_compactSpace.mp compact_tube
  let : Nonempty Tube := ⟨⟨(0,0),by simp [Tube]⟩⟩
  let G : Tube → X := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := cf.comp continuous_subtype_val
  have emb := cg.isClosedEmbedding inj
  let j := invFun G
  have back (x) (hx : x ∈ F '' Tube) : G (j x) = x := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact congrArg G (leftInverse_invFun inj (⟨p,hp⟩ : Tube))
  have cj : ContinuousOn j (F '' Tube) := by
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact continuous_id.continuousOn.congr back
  exact ⟨fun x => (j x).val,continuous_subtype_val.comp_continuousOn cj,
    fun x => (j x).property,fun p hp =>
      congrArg Subtype.val (leftInverse_invFun inj (⟨p,hp⟩ : Tube)),back⟩

/-- The external map on D is identity off the tube. Over the tube
its new transverse coordinate has norm one. -/
theorem push (cf : Continuous F) (hi : InjOn F Tube) (ho : IsOpen (F '' OpenTube))
    (cD : IsClosed D) {f : I → Strip} (cp : Continuous f)
    (one : (f 1).1 = (f 0).1 + 1) (same : (f 1).2 = (f 0).2)
    (inside : ∀ t, ‖(f t).2‖ < 1)
    (avoid : ∀ t, F (wrap (f t)) ∉ D) :
    ∃ (R : X → X) (g : Domain → Z), ContinuousOn R D ∧
      (∀ x ∈ D, R x ∈ exterior F) ∧
      (∀ x ∈ D, x ∈ exterior F → R x = x) ∧
      ContinuousOn g (Tube ∩ F ⁻¹' D) ∧
      ∀ p ∈ Tube, F p ∈ D → ‖g p‖ = 1 ∧ R (F p) = F (p.1,g p) := by
  classical
  let S := Tube ∩ F ⁻¹' D
  have cS : IsClosed S := compact_tube.isClosed.inter (cD.preimage cf)
  have safe_f (t : I) : f t ∈ safe S := ⟨inside t,fun m => avoid t m.2⟩
  obtain ⟨g,cg,ng,eg⟩ := to_rim cS inter_subset_left cp safe_f one same
  obtain ⟨j,cj,mj,e,b⟩ := decode cf hi
  let R (x : X) := if x ∈ F '' Tube then F ((j x).1,g (j x)) else x
  have act (p) (hp : p ∈ Tube) (hd : F p ∈ D) :
      ‖g p‖ = 1 ∧ R (F p) = F (p.1,g p) := by
    refine ⟨ng p ⟨hp,hd⟩,?_⟩
    simp only [R,ite_eq_left (mem_image_of_mem F hp),e p hp]
  have fix (x) (hx : x ∈ D) (out : x ∈ exterior F) : R x = x := by
    by_cases u : x ∈ F '' Tube
    · obtain ⟨p,hp,rfl⟩ := u
      have unit : ‖p.2‖ = 1 := le_antisymm hp (le_of_not_gt fun h => out ⟨p,h,rfl⟩)
      rw [(act p hp hx).2,eg p ⟨hp,hx⟩ unit]
    exact ite_eq_right u
  have cover : D = D ∩ (F '' Tube) ∪ D ∩ exterior F := by
    ext x
    constructor
    · intro hx
      by_cases o : x ∈ F '' OpenTube
      · obtain ⟨p,hp,rfl⟩ := o
        exact Or.inl ⟨hx,p,(show ‖p.2‖ < 1 from hp).le,rfl⟩
      exact Or.inr ⟨hx,o⟩
    rintro (h|h) <;> exact h.1
  refine ⟨R,g,?_,?_,fix,cg,act⟩
  · have sub : MapsTo j (D ∩ (F '' Tube)) S := by
      intro x hx
      exact ⟨mj x,show F (j x) ∈ D from (b x hx.2).symm ▸ hx.1⟩
    have c := cj.mono (show D ∩ (F '' Tube) ⊆ F '' Tube from inter_subset_right)
    rw [cover]
    apply ContinuousOn.union_of_isClosed _ _ (cD.inter (compact_tube.image cf).isClosed)
      (cD.inter ho.isClosed_compl)
    · exact (cf.comp_continuousOn (c.fst.prodMk (cg.comp c sub))).congr
        (fun x hx => ite_eq_left hx.2)
    · exact continuous_id.continuousOn.congr (fun x hx => fix x hx.1 hx.2)
  · intro x hx
    by_cases u : x ∈ F '' Tube
    · obtain ⟨p,hp,rfl⟩ := u
      rw [(act p hp hx).2]
      exact mem_exterior hi (p := (p.1,g p)) (act p hp hx).1
    have o : x ∈ exterior F := by
      rintro ⟨p,hp,rfl⟩
      exact u ⟨p,(show ‖p.2‖ < 1 from hp).le,rfl⟩
    rwa [fix x hx o]

end
end Tame.Turn
end

/-! ## Intrexagon.Carrier -/
section

/-!
# The exterior implication for a winding-one carrier

A possibly wild knot lies inside a topological solid torus.  A filling of
any signed escape can be moved to the exterior of the torus.  The new
loop still has the original longitudinal degree.
-/
namespace Tame
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Ray.Box
open scoped OnePoint
noncomputable section
variable {E : Type} [TopologicalSpace E] [T2Space E]
  {K : Knot} {F : Domain → E} {e : OnePoint Space ≃ₜ E} {ρ : ℝ}

/-- Orient the longitudinal coordinate so that the winding is one. -/
structure Carrier (K : Knot) (e : OnePoint Space ≃ₜ E) (F : Domain → E) where
  continuous : Continuous F
  injective : InjOn F DoubleTube
  interior : IsOpen (F '' OpenDouble)
  a : ℝ → ℝ
  b : ℝ → Turn.Z
  ca : Continuous a
  cb : Continuous b
  shift : ∀ x (n : ℤ), a (x+n) = a x + n
  seam : b 1 = b 0
  bound : ∀ x, ‖b x‖ < 1
  reads : ∀ x, F (modOne (a x),b x) = e (K.curve x)

namespace Carrier
variable (C : Carrier K e F)
include C

theorem radius :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ MapsTo (e ∘ OnePoint.some) (Ray.Tube K ρ) (F '' Tube) := by
  have sub : range K.curve ⊆ (e ∘ OnePoint.some) ⁻¹' (F '' OpenTube) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,C.bound t,C.reads t⟩
  obtain ⟨r,hr,near⟩ := (Ray.knot_compact K).exists_thickening_subset_open
    ((unit_open F C.continuous C.injective C.interior).preimage (e.continuous.comp OnePoint.continuous_coe)) sub
  let ρ := min (r/2) (1/20)
  refine ⟨ρ,lt_min (by positivity) (by norm_num),lt_of_le_of_lt (min_le_right _ _)
    (by norm_num),?_⟩
  rintro x ⟨y,hy,d⟩
  have bound : ρ ≤ r/2 := min_le_left _ _
  obtain ⟨p,hp,eq⟩ := near (mem_thickening_iff.mpr ⟨y,hy,show dist x y < r by linarith⟩)
  exact ⟨p,(show ‖p.2‖ < 1 from hp).le,eq⟩

section

theorem exterior_of_escape (near : MapsTo (e ∘ OnePoint.some) (Ray.Tube K ρ) (F '' Tube))
    {n : ℤ} (esc : RayEscape K ρ n) : ExteriorWinding F n := by
  obtain ⟨J,cJ,mJ,left,back⟩ := Turn.decode C.continuous (unit_inj F C.injective)
  obtain ⟨u,A,B,cu,eu,cA,cB,sA,sB,inside,away,start,join,finish⟩ := esc
  let E0 := e ∘ (OnePoint.some : Space → OnePoint Space)
  have ec : Continuous E0 := e.continuous.comp OnePoint.continuous_coe
  let L (p : I × I) := J (E0 (A (p.2,p.1)))
  have cl : Continuous L :=
    cJ.comp_continuous (ec.comp (cA.comp continuous_swap))
      (fun p => near (inside _))
  have sl (s : I) : L (s,1) = L (s,0) := by simp only [L,sA]
  obtain ⟨w,cw,lw,ew⟩ := PhaseEdges.circle_lift_transport (fun p => (L p).1) cl.fst
    (fun s => congrArg Prod.fst (sl s)) (a := C.a ∘ u) (n := n) (C.ca.comp cu)
    (fun t => by
      change modOne (C.a (u t)) = (J (E0 (A (t,0)))).1
      unfold E0
      rw [comp_apply,start,← C.reads,left _ (C.bound (u t)).le])
    (by simp only [comp_apply,eu,C.shift])
  let Y : I × I → E := e ∘ B
  have cY : Continuous Y := e.continuous.comp cB
  let path (t : I) : Turn.Strip := (C.a t,C.b t)
  have cp : Continuous path := (C.ca.comp continuous_subtype_val).prodMk
    (C.cb.comp continuous_subtype_val)
  have one : (path 1).1 = (path 0).1 + 1 := by
    simpa [path] using C.shift 0 1
  have clear (t : I) : F (Turn.wrap (path t)) ∉ range Y := by
    rintro ⟨p,hp⟩
    change e (B p) = F (modOne (C.a t),C.b t) at hp
    rw [C.reads] at hp
    exact away p ⟨K.curve t,mem_range_self _,(e.injective hp).symm⟩
  obtain ⟨R,g,cR,rout,_,cg,act⟩ := Turn.push C.continuous (unit_inj F C.injective)
    (unit_open F C.continuous C.injective C.interior) (isCompact_range cY).isClosed
    cp one C.seam (fun t => C.bound t) clear
  let P (x : I) := L (1,x)
  have cP : Continuous P := cl.comp (continuous_const.prodMk continuous_id)
  have link (x : I) : F (P x) = Y (x,0) := by
    change F (P x) = e (B (x,0))
    rw [join]
    exact back _ (near (inside (x,1)))
  have hp (x : I) : P x ∈ Tube ∩ F ⁻¹' range Y :=
    ⟨mJ _,(show F (P x) ∈ range Y from ⟨(x,0),(link x).symm⟩)⟩
  let V (x : I) := ((P x).1,g (P x))
  have cv : Continuous V := cP.fst.prodMk (cg.comp_continuous cP hp)
  have ok (x : I) := act (P x) (hp x).1 (hp x).2
  have cH : Continuous (R ∘ Y) := cR.comp_continuous cY (fun _ => mem_range_self _)
  let H (p : I × I) : ↥((core F)ᶜ) :=
    ⟨R (Y (p.2,p.1)),exterior_subset F (rout _ (mem_range_self _))⟩
  have hcont : Continuous H := (cH.comp continuous_swap).subtype_mk _
  refine ⟨V,w,cv,?_,?_,cw,lw,ew,fun x => H (0,x),?_,H,hcont,fun _ => rfl,?_,?_⟩
  · exact congrArg (fun z : Domain => (z.1,g z)) (sl 1)
  · intro x
    change 0 < ‖g (P x)‖ ∧ ‖g (P x)‖ ≤ 1
    rw [(ok x).1]
    exact ⟨zero_lt_one,le_rfl⟩
  · intro x
    change R (Y (x,0)) = F (V x)
    rw [← link,(ok x).2]
  · intro t
    apply Subtype.ext
    simp only [H,Y,comp_apply,finish]
  · intro t
    apply Subtype.ext
    simp only [H,Y,comp_apply,sB]

theorem total_of_escapes (near : MapsTo (e ∘ OnePoint.some) (Ray.Tube K ρ) (F '' Tube))
    (total : Winding.Total (RayEscape K ρ) 1) : TotalOne F := by
  obtain ⟨ns,w,one⟩ := total
  exact ⟨ns,fun n hn => C.exterior_of_escape near (w n hn),one⟩

end
end Carrier
end
end Tame
end

/-! ## Intrexagon.Escape -/
section

/-!
# An obstruction for arbitrary embedded circles

This part of the proof requires no hypothesis of local flatness.
All loops and homotopies use the actual embedded circle.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable {K : Knot} {ρ : ℝ}

/-- The signed obstruction suffices without a chart. -/
theorem hits_of_no_escapes (hp : 0 < ρ) (hs : ρ < 1/10)
    (no : ¬ Winding.Total (RayEscape K ρ) 1) : ManyHits K (Option Bool) := by
  obtain ⟨τ,σ,m⟩ := knot_margins K hp
  obtain ⟨f,hf,ef⟩ := knot_cutoff K m.tau_pos hp hs
  refine ⟨ρ,hp,hs,τ,σ,m,?_⟩
  intro R cR eR hclose G cG eG neg pos
  by_contra fail
  apply no
  apply many_escapes_of_no_overlap K m hs hf ef cR eR hclose G cG eG neg pos
  rintro ⟨x,hit,hzero⟩
  obtain ⟨r,hr,a,ha,ea⟩ := (marked_iff K (R := slice R x.2) (f := f)
    (C := red τ) (z := x.1)).mp hit.1
  obtain ⟨s,ht,b,hb,eb⟩ := (marked_iff K (R := slice R x.2) (f := f)
    (C := blue τ) (z := x.1)).mp hit.2
  have lower := (hf.bounds x.1).1.le
  have pr : r ∈ Icc 0 (lastStation K) := ⟨lower.trans hr.1,hr.2⟩
  have ps : s ∈ Icc 0 (lastStation K) := ⟨lower.trans ht.1,ht.2⟩
  exact fail ⟨x,a,b,r,s,hzero,ha,hb,pr,ps,ea,eb,hf.counted _ _ hr.1,hf.counted _ _ ht.1⟩

end
end Tame.Ray.Box
end

/-! ## Intrexagon.Satellite -/
section

/-!
# A winding-one solid torus criterion for wild or tame knots

The chart is in a copy of three-space inside the one-point
compactification. Its position relative to infinity is arbitrary.
Only the containing torus needs a PL model.
-/
namespace Tame
open Set Function Topology WeakSakuma WeakSakuma.Radial Ray.Box
noncomputable section
variable {K : Knot}

theorem Carrier.total_of_uncertified {X : Type} [TopologicalSpace X] [T2Space X]
    {F : Domain → X} {e : OnePoint Space ≃ₜ X}
    (C : Carrier K e F) (absent : ¬ Minor.HasCertificate K) : TotalOne F := by
  obtain ⟨ρ,pos,small,near⟩ := C.radius
  apply C.total_of_escapes near
  by_contra no
  exact absent (certificate_of_hits (hits_of_no_escapes pos small no))

theorem Carrier.total_of_absent {X : Type} [TopologicalSpace X] [T2Space X]
    {F : Domain → X} {e : OnePoint Space ≃ₜ X}
    (C : Carrier K e F) (absent : ¬ HasTrefoilHexagon K) : TotalOne F :=
  C.total_of_uncertified (fun h => absent h.inscribed)

end
end Tame
end

/-! ## Intrexagon.WallArrangement -/
section

/-! # Build a marked exterior triangulation from a boundary chart -/
namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {R : ℝ}

theorem Wall.presentation (w : Wall F) (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (big : F '' Tube ⊆ Metric.ball (0:R3) R) (m : ℤ) :
    ∃ P : Presentation F R, P.Adapted m := by
  have poly := (w.polygon cf m).hulls
  obtain ⟨J,fj,A,eq,sat⟩ := exterior_arrangement_from_boundary cf hi ho w.planes R poly
  exact ⟨A.presentation eq,⟨A.center,fun _ => rfl⟩,A.exterior_links eq cf hi ho big,
    ⟨{i | A.center i ∈ range (slope F m)},fun x => A.point_marked_iff sat x.property⟩,
    fun x p => A.cover_dim poly.flat_cover sat x.property p⟩

end
end WeakSakuma
end

/-! ## Intrexagon.WallDisk -/
section

/-! # An embedded exterior disk using only a PL parametrization on the wall
This is the relative part of the winding-one argument. It is independent of
the regularity of the core, including at any exceptional interior points. -/
namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {R : ℝ}

theorem Wall.disk (w : Wall F) (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ m, Nonempty (SlopeSquare F m) := by
  obtain ⟨m,em,f,h⟩ := winding_one_disk r3_dim cf hi ho total
  obtain ⟨R,b⟩ := ((compact_tube.image cf).union
    (isCompact_range h.cont)).isBounded.subset_ball 0
  have big : F '' Tube ⊆ Metric.ball (0:R3) R := subset_union_left.trans b
  have small := subset_union_right.trans b
  obtain ⟨P,ad⟩ := w.presentation cf hi ho big m
  have poly := w.polygon cf m
  have flat := P.flat_tower_of_lines cf poly.hulls.flat_cover h em (h.in_exterior hi small)
    (fun H => H.flat_top cf h em ad small (H.atlas cf hi ho big ad))
  obtain ⟨g,gf,edge⟩ := w.boundary m
  obtain ⟨d,c,i,l,bd,o⟩ := (flat.loose poly.hulls).prescribe em.isEmbedding em.injective gf edge
  exact ⟨m,⟨d,c,i,Tame.Poly.formulas_iff.mpr l,bd,o⟩⟩

end
end WeakSakuma
end

/-! ## Intrexagon.SubdivisionDisk -/
section

/-! # The longitude disk for any winding-one subdivision with a PL wall
An arbitrary ambient change of coordinates is allowed. The closed tube
and its central curve need not have piecewise linear parametrizations. -/
namespace Tame
open Set Function Topology WeakSakuma WeakSakuma.Radial
noncomputable section
variable {K : Knot} {e : OnePoint Space ≃ₜ OnePoint R3} {F : Domain → R3}

theorem Carrier.disk_of_uncertified (C : Carrier K e (OnePoint.some ∘ F)) (w : Wall F)
    (no : ¬ Minor.HasCertificate K) :
    ∃ m : ℤ, Nonempty (SlopeSquare F m) ∧
      Spans (slope (e.symm ∘ OnePoint.some ∘ F) m) ((e.symm ∘ OnePoint.some ∘ F) '' Tube)ᶜ := by
  have c : Continuous F :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr C.continuous
  have i : InjOn F DoubleTube := fun _ a _ b eq => C.injective a b (congrArg OnePoint.some eq)
  have o : IsOpen (F '' OpenDouble) := by
    have q := C.interior
    rw [image_comp] at q
    simpa only [OnePoint.coe_injective.preimage_image] using q.preimage OnePoint.continuous_coe
  obtain ⟨m,⟨d⟩⟩ := w.disk c i o (C.total_of_uncertified no)
  obtain ⟨g,emb,bd,int⟩ := d.spans
  let j := e.symm ∘ (OnePoint.some : R3 → OnePoint R3)
  have ej : IsEmbedding j := e.symm.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  refine ⟨m,⟨d⟩,j ∘ g,(ej.continuous.comp emb.continuous).isClosedEmbedding
    (ej.injective.comp emb.injective),fun s => congrArg j (bd s),?_⟩
  rintro z hz ⟨x,hx,eq⟩
  exact int z hz ⟨x,hx,ej.injective eq⟩

theorem Carrier.exterior_disk (C : Carrier K e (OnePoint.some ∘ F)) (w : Wall F)
    (no : ¬ HasTrefoilHexagon K) :
    ∃ m : ℤ, Nonempty (SlopeSquare F m) ∧
      Spans (slope (e.symm ∘ OnePoint.some ∘ F) m) ((e.symm ∘ OnePoint.some ∘ F) '' Tube)ᶜ :=
  C.disk_of_uncertified w (fun h => no h.inscribed)

end
end Tame
end

/-! ## Intrexagon.TubeCarrier -/
section

/-! # The actual trimmed tube supplies the winding-one exterior disk -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F G : Domain → R3} {x : R3} {t : T}
  {a b r : ℝ}
variable {K : Knot} {w : ℝ → R3}

theorem InSpace.carrier (p : InSpace R E F) (r : Reads K R w) (t : Lining F) :
    ∃ G, Nonempty (Carrier K E (OnePoint.some ∘ G)) ∧ Wall G ∧ EqOn G F Tube := by
  obtain ⟨G,c,i,o,g,l⟩ := t.extension
  have j : IsOpen ((OnePoint.some ∘ G) '' OpenDouble) := by
    rw [image_comp]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ o
  have b : (w 1).2 = (w 0).2 := by simpa using congrArg Prod.snd (r.shift 0 1)
  have a (x) (n : ℤ) : (w (x+n)).1 = (w x).1 + n := congrArg Prod.fst (r.shift _ _)
  refine ⟨G,⟨OnePoint.continuous_coe.comp c,
    fun _ h _ k e => i h k (OnePoint.coe_injective e),j,
    fun x => (w x).1,fun x => (w x).2,r.cont.fst,r.cont.snd,a,b,r.bound,?_⟩,l,g⟩
  intro x
  have m : Turn.wrap (w x) ∈ Tube := (r.bound x).le
  change (↑(G (Turn.wrap (w x))) : World) = E (onK K x)
  rw [g m,← p.agrees _ m,r.reads]

theorem InSpace.disk (p : InSpace R E F) (r : Reads K R w) (t : Lining F)
    (n : ¬ Minor.HasCertificate K) : ∃ m, Nonempty (SlopeSquare F m) := by
  obtain ⟨G,⟨c⟩,q,e⟩ := p.carrier r t
  obtain ⟨m,⟨D⟩,_⟩ := c.disk_of_uncertified q n
  have a : slope G m = slope F m := funext fun _ => e (rim_norm _).le
  unfold SlopeSquare at D
  rw [a,e.image_eq] at D
  exact ⟨m,⟨D⟩⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.GermMerge -/
section

/-! # Combining compatible ambient sign germs on a compact subset -/
namespace Tame.Sides
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {x y : R3} {A B C : Set R3} {g h : R3 → ℝ} {r : R3 → R3 → ℝ}

theorem merge_closed (c : IsClosed A) (d : IsClosed B)
    (m : ∀ x ∈ A, g =ᶠ[𝓝 x] r x) (n : ∀ x ∈ B, h =ᶠ[𝓝 x] r x) :
    ∃ f, ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] r x := by
  classical
  let E := {x | g =ᶠ[𝓝 x] h}
  have o : IsOpen E := isOpen_setOfPred_eventually_nhds
  have b : A ⊆ Bᶜ ∪ E := fun x i => or_iff_not_imp_left.mpr fun j =>
    (m x i).trans (n x (not_not.mp j)).symm
  obtain ⟨U,u,t,s⟩ := normal_exists_closure_subset c (d.isOpen_compl.union o) b
  let f y := if y ∈ U then g y else h y
  refine ⟨f,?_⟩
  rintro x (i|i)
  · refine EventuallyEq.trans ?_ (m x i)
    filter_upwards [u.mem_nhds (t i)] with y j
    exact ite_eq_left j
  refine EventuallyEq.trans ?_ (n x i)
  by_cases j : x ∈ closure U
  · have w : g =ᶠ[𝓝 x] h := (s j).resolve_left (fun z => z i)
    filter_upwards [w] with y l
    simp [f,l]
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds j] with y l
  exact ite_eq_right (fun a => l (subset_closure a))

theorem merge_compact (c : IsCompact C) (w : ∀ x ∈ C, ∀ᶠ y in 𝓝[C] x, r x =ᶠ[𝓝 y] r y) :
    ∃ f, ∀ x ∈ C, f =ᶠ[𝓝 x] r x := by
  suffices h : ∃ f, ∀ x ∈ closure C ∩ C, f =ᶠ[𝓝 x] r x from
    by rw [c.isClosed.closure_eq,inter_self] at h; exact h
  apply c.induction_on (p := fun A => ∃ f, ∀ x ∈ closure A ∩ C, f =ᶠ[𝓝 x] r x)
  · exact ⟨0,by simp⟩
  · rintro _ _ t ⟨g,h⟩
    exact ⟨g,fun x i => h _ ⟨closure_mono t i.1,i.2⟩⟩
  · rintro _ _ ⟨g,h⟩ ⟨u,v⟩
    rw [closure_union,union_inter_distrib_right]
    exact merge_closed (isClosed_closure.inter c.isClosed) (isClosed_closure.inter c.isClosed) h v
  intro x m
  obtain ⟨D,n,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (w x m)
  obtain ⟨δ,i,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x i),r x,?_⟩
  rw [isClosed_closedBall.closure_eq]
  exact fun _ t => b ⟨j t.1,t.2⟩

end
end Tame.Sides
end

/-! ## Intrexagon.GermSides -/
section

/-! # Transporting choices of ambient germs along a plane parametrization -/
namespace Tame.Sides
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {x : R3} {S : Set R3} {g h : R3 → ℝ} {r : R3 → R3 → ℝ}
variable {d : Plane → R3} {u v : Plane → ℝ} {z : Plane}
open Classical

def label (r : R3 → R3 → ℝ) (g : R3 → ℝ) (x : R3) :=
  if g =ᶠ[𝓝 x] r x then (1:ℝ) else -1

theorem label_eq (e : g =ᶠ[𝓝 x] h) : label r g x = label r h x := by
  unfold label
  rw [show (g =ᶠ[𝓝 x] r x) = (h =ᶠ[𝓝 x] r x) from propext
    ⟨fun w => e.symm.trans w,fun w => e.trans w⟩]

theorem label_nonzero : label r g x ≠ 0 := by unfold label; split <;> norm_num

theorem label_neg (k : Nearby S (r x) x) (m : Nearby S g x) (t : Two S x) :
    label r (-g) x = -label r g x := by
  rcases m.unique (fun _ => t) k with i|i
  · have n : ¬ -g =ᶠ[𝓝 x] r x := fun j => m.distinct (i.trans j.symm)
    simp [label,i,n]
  have n : ¬ g =ᶠ[𝓝 x] r x := fun j => k.distinct (j.symm.trans i)
  have b : -g =ᶠ[𝓝 x] r x := by simpa using i.neg
  simp [label,n,b]

theorem label_unique (k : Nearby S (r x) x) (m : Nearby S g x) (n : Nearby S h x)
    (t : Two S x) (e : label r g x = label r h x) : g =ᶠ[𝓝 x] h := by
  rcases m.unique (fun _ => t) n with l|l
  · exact l
  have b := (label_eq (r:=r) l).trans (label_neg k n t)
  exact (label_nonzero (r:=r) (g:=h) (x:=x) (by linarith)).elim

def Knows (S : Set R3) (d : Plane → R3) (r : R3 → R3 → ℝ)
    (u : Plane → ℝ) (z : Plane) : Prop :=
  ∃ g, Nearby S g (d z) ∧ u =ᶠ[𝓝 z] label r g ∘ d

theorem choices_along (c : Continuous d) (k : ∀ z, Nearby S (r (d z)) (d z))
    (t : ∀ z, Two S (d z)) : Choices (Knows S d r) := by
  have j {g} {z} (m : Nearby S g (d z)) : ∀ᶠ w in 𝓝 z, Nearby S g (d w) :=
    (c.tendsto z).eventually (Filter.Eventually.eventually_nhds m)
  have neg {g} {z} (m : Nearby S g (d z)) :
      -(label r g ∘ d) =ᶠ[𝓝 z] label r (-g) ∘ d :=
    (j m).mono fun w n => (label_neg (k w) n (t w)).symm
  constructor
  · intro z
    exact ⟨_,(j (k z)).mono fun w m => ⟨_,m,.rfl⟩⟩
  · rintro z u v ⟨g,m,e⟩ l
    exact ⟨g,m,l.symm.trans e⟩
  · rintro z u ⟨g,m,e⟩
    exact ⟨-g,Filter.Eventually.mono m (fun _ n => n.neg),e.neg.trans (neg m)⟩
  · rintro z u v ⟨g,m,e⟩ ⟨h,n,l⟩
    have eq {g h : R3 → ℝ} (a : g =ᶠ[𝓝 (d z)] h) :
        label r g ∘ d =ᶠ[𝓝 z] label r h ∘ d :=
      ((c.tendsto z).eventually a.eventuallyEq_nhds).mono fun _ b => label_eq b
    rcases m.unique (fun _ => t z) n with a|a
    · exact Or.inl (e.trans ((eq a).trans l.symm))
    exact Or.inr (e.trans ((eq a).trans ((neg n).symm.trans l.neg.symm)))
  rintro z u ⟨g,m,e⟩ w
  have b : u z = -u z := w.eq_of_nhds
  exact label_nonzero (r:=r) (x:=d z) (g:=g) (e.eq_of_nhds.symm.trans (by linarith))

end
end Tame.Sides
end

/-! ## Intrexagon.GermDisk -/
section

/-! # A continuous choice of local sides along an embedded closed disk -/
namespace Tame.Sides
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {x y : R3} {S A : Set R3} {g h : R3 → ℝ} {r : R3 → R3 → ℝ}
variable {d : Plane → R3} {u v : Plane → ℝ} {z : Plane}
open Classical
open Poly

theorem sign_along (c : Continuous d) (k : ∀ z, Nearby S (r (d z)) (d z))
    (t : ∀ z, Two S (d z)) : ∃ g : Plane → R3 → ℝ, (∀ z, Nearby S (g z) (d z)) ∧
      ∀ z, ∀ᶠ w in 𝓝 z, g z =ᶠ[𝓝 (d w)] g w := by
  obtain ⟨u,l⟩ := (choices_along c k t).global_sign
  unfold Knows at l
  choose g n b using l
  refine ⟨g,n,fun z => ?_⟩
  filter_upwards [b z,(c.tendsto z).eventually
    (Filter.Eventually.eventually_nhds (n z))] with w e m
  exact label_unique (k w) m (n w) (t w) (e.symm.trans (b w).eq_of_nhds)

theorem slab_retract :
    ∃ j : Plane → Plane, Continuous j ∧ (∀ z, j z ∈ slab) ∧ EqOn j id slab := by
  let f z := max 1 ‖(z:Plane)‖
  have c : Continuous f := continuous_const.max continuous_norm
  have p (z) : 0 < f z := lt_max_of_lt_left one_pos
  refine ⟨fun z => (f z)⁻¹ • z,(c.inv₀ fun z => (p z).ne').smul continuous_id,?_,?_⟩
  · intro z
    change ‖(f z)⁻¹ • z‖ ≤ 1
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (p z).le),inv_mul_le_iff₀ (p z),mul_one]
    exact le_max_right _ _
  intro z h
  dsimp [f]
  rw [max_eq_left h,inv_one,one_smul]

theorem disk_signs (c : Fit d slab A) (k : ∀ x ∈ A, ∃ g, Nearby S g x)
    (t : ∀ x ∈ A, Two S x) : ∃ g, ∀ x ∈ A, Nearby S g x := by
  choose! r q using k
  obtain ⟨j,o,i,e⟩ := slab_retract
  have h : Continuous (d ∘ j) := c.cont.comp_continuous o i
  have m (w) : (d ∘ j) w ∈ A := c.maps (i w)
  obtain ⟨g,n,b⟩ := sign_along h (fun w => q _ (m w)) (fun w => t _ (m w))
  let v := invFunOn d slab
  have u (x) (i : x ∈ A) : (d ∘ j) (v x) = x := by
    rw [comp_apply,e ((c.inverse slab_compact).maps i),id_eq]
    exact c.right i
  have z : ∀ x ∈ A, ∀ᶠ y in 𝓝[A] x, (g ∘ v) x =ᶠ[𝓝 y] (g ∘ v) y := by
    intro x i
    filter_upwards [((c.inverse slab_compact).cont x i).eventually (b (v x)),self_mem_nhdsWithin]
      with y a l
    rw [u y l] at a
    exact a
  obtain ⟨f,w⟩ := merge_compact (c.compact slab_compact) z
  refine ⟨f,fun x i => ?_⟩
  have a := n (v x)
  rw [u x i] at a
  exact a.change (w x i).symm

open Tame.Cut Subdivision

theorem coherent_disk {e : Plane → R3} (p : Disk d) (q : Disk e) (j : panel e ⊆ face d) :
    ∃ g, ∀ x ∈ panel e, Nearby (panel d) g x := by
  apply disk_signs (Fit.inclusion q.cont q.inj)
  · intro x i
    obtain ⟨z,h,rfl⟩ := j i
    obtain ⟨_,_,_,l⟩ := local_disk p h
    exact ⟨_,l.nearby⟩
  intro x i
  obtain ⟨z,h,rfl⟩ := j i
  obtain ⟨_,_,_,l⟩ := local_disk p h
  exact l.two

end
end Tame.Sides
end

/-! ## Intrexagon.DiskOutward -/
section

/-! # Choosing the side away from an adjacent connected region -/
namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Sides Poly Banks Subdivision
noncomputable section
variable {x y : R3} {S D L U V W : Set R3} {f g : R3 → ℝ} {e : Plane → R3}

def pointsInto (f : R3 → ℝ) (U : Set R3) (x : R3) := ∀ᶠ y in 𝓝 x, y ∈ U → 0 < f y

theorem local_points (p : Nearby S f x) (q : LocalSide U x) (i : x ∈ closure U)
    (m : Disjoint U S) : pointsInto f U x ∨ pointsInto (-f) U x := by
  let B := {y | Signed S f y}
  obtain ⟨A,r,c,l⟩ := q B p
  obtain ⟨M,n,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp l
  obtain ⟨z,t,h⟩ := mem_closure_iff_nhds.mp i M n
  have v : ∀ᶠ y in 𝓝 x, y ∈ U → f y = f z := by
    filter_upwards [n] with y a j
    exact Signed.constant (D:=B) (S:=S) c
      (fun _ k => ⟨(r k).1,disjoint_left.mp m (r k).2⟩)
      (fun _ w => w) (b ⟨a,j⟩) (b ⟨t,h⟩)
  rcases (((r (b ⟨t,h⟩)).1).2 (disjoint_left.mp m h)).1 with e|e
  · exact Or.inl (v.mono fun _ a k => by rw [a k,e]; exact one_pos)
  exact Or.inr (v.mono fun _ a k => by rw [Pi.neg_apply,a k,e,neg_neg]; exact one_pos)

theorem outward (p : ∀ x ∈ L, Nearby S f x) (q : Split W U V)
    (c : IsPreconnected (L ∩ closure U)) (m : Disjoint U S) (j : L ⊆ S) :
    ∃ g, (∀ x ∈ L, Nearby S g x) ∧ (∀ x ∈ L, ∀ᶠ y in 𝓝 x,
      0 < g y → y ∉ S ∪ closure U) := by
  have a (x) (i : x ∈ L ∩ closure U) : x ∈ W :=
    (q.left.edge.subset i.2).resolve_left (disjoint_right.mp m (j i.1))
  have o (f) : IsOpen {x | pointsInto f U x} := isOpen_setOfPred_eventually_nhds
  have sep : Disjoint ((L ∩ closure U) ∩ {x | pointsInto f U x})
      ((L ∩ closure U) ∩ {x | pointsInto (-f) U x}) := by
    apply disjoint_left.mpr
    rintro x ⟨i,r⟩ ⟨_,s⟩
    obtain ⟨y,⟨e,h⟩,u⟩ := q.left.meet (a _ i) (inter_mem r s)
    exact (neg_pos.mp (h u)).not_gt (e u)
  have alt : L ∩ closure U ⊆ {x | pointsInto f U x} ∨
      L ∩ closure U ⊆ {x | pointsInto (-f) U x} := by
    apply isPreconnected_iff_subset_of_disjoint.mp c _ _ (o _) (o _)
      (fun x i => local_points (p x i.1) (q.left.near _ (a x i)) i.2 m)
    exact not_nonempty_iff_eq_empty.mp (by
      rintro ⟨x,k,h,t⟩
      exact disjoint_left.mp sep ⟨k,h⟩ ⟨k,t⟩)
  obtain ⟨g,l,r⟩ : ∃ g, (∀ x ∈ L, Nearby S g x) ∧ ∀ x ∈ L ∩ closure U,
      ∀ᶠ y in 𝓝 x, y ∈ U → g y < 0 := by
    rcases alt with h|h
    · exact ⟨-f,fun x i => Filter.Eventually.mono (p x i) fun _ m => m.neg,
        fun _ i => Filter.Eventually.mono (h i) fun _ t b => neg_lt_zero.mpr (t b)⟩
    exact ⟨f,p,fun _ i => Filter.Eventually.mono (h i) fun _ t b => neg_pos.mp (t b)⟩
  refine ⟨g,l,fun x i => ?_⟩
  have e : ∀ᶠ y in 𝓝 x, y ∈ U → g y < 0 := by
    by_cases t : x ∈ closure U
    · exact r _ ⟨i,t⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds t] with y n u
    exact (n (subset_closure u)).elim
  filter_upwards [l x i,e.eventually_nhds] with y s n h
  have v : y ∉ S := fun t => h.ne' (s.1 t).1
  refine not_or.mpr ⟨v,?_⟩
  intro b
  obtain ⟨z,⟨k,t⟩,u⟩ := mem_closure_iff_nhds.mp b _ (inter_mem n (s.2 v).2)
  exact (k u).not_ge (t.symm ▸ h.le)

end
end Tame.Cut
end

/-! ## Intrexagon.DiskWeight -/
section

/-! # A PL height supported on the open part of a subdisk -/
namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Sides Poly Banks Subdivision
noncomputable section
variable {x y : R3} {D V : Set R3} {f g : R3 → ℝ} {d e : Plane → R3}

theorem local_level (p : Disk d) (i : x ∈ face d) (n : Nearby (panel d) f x) :
    LevelAt (panel d) f x := by
  obtain ⟨z,m,rfl⟩ := i
  exact level_of_chart n (local_disk p m)

theorem face_closed (p : Disk d) (q : Disk e) (j : panel e ⊆ panel d) :
    IsClosed (panel d \ face e) := by
  have g := (Fit.inclusion p.cont p.inj).inverse slab_compact
  have s : Surface (panel d) := fun _ _ => ⟨_,_,self_mem_nhdsWithin,g.cont,g.inj⟩
  apply isClosed_of_closure_subset
  intro y h
  refine ⟨closure_minimal sdiff_subset p.compact.isClosed h,?_⟩
  intro n
  obtain ⟨V,a,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (s.disk q j y n)
  obtain ⟨_,i,k,t⟩ := mem_closure_iff_nhds.mp h V a
  exact t (b ⟨i,k⟩)

end
end Tame.Cut
end

/-! ## Intrexagon.DiskParallel -/
section

/-! # A parallel PL disk with its prescribed rim unchanged -/
namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Sides Poly Banks Subdivision
noncomputable section
variable {x y : R3} {U V W : Set R3} {f g : R3 → ℝ} {d e : Plane → R3}

theorem parallel_disk (p : Disk d) (q : Disk e) (j : panel e ⊆ face d)
    (t : Split W U V) (c : IsPreconnected (panel e ∩ closure U))
    (m : Disjoint U (panel d)) :
    ∃ h, Disk h ∧ EqOn h e Poly.edge ∧ Disjoint (face h) (panel d ∪ closure U) := by
  have a := j.trans (face_sub d)
  obtain ⟨f,r⟩ := coherent_disk p q j
  obtain ⟨g,b,l⟩ := outward r t c m a
  obtain ⟨w,k⟩ := face_weight q a (face_closed p q a)
  let O := {x | ∀ᶠ y in 𝓝 x, 0 < g y → y ∉ panel d ∪ closure U}
  have o : IsOpen O := isOpen_setOfPred_eventually_nhds
  have i : panel e ⊆ O := fun x n => l x n
  obtain ⟨G,v,z,u⟩ := k.raise_region sdiff_subset
    (fun x n => local_level p (j n) (b x n)) q.compact a o i
  have y : Form (panel e) G := v.pl.1 _ q.compact
  refine ⟨G ∘ e,⟨G.continuous.comp_continuousOn q.cont,
    fun _ h _ k eq => q.inj h k (G.injective eq), y.comp q.pl (mapsTo_image _ _)⟩,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact z ⟨a (seam_sub _ (mem_range_self s)),disjoint_right.mp q.exclude (mem_range_self _)⟩
  apply disjoint_left.mpr
  rintro _ ⟨x,h,rfl⟩
  have n := face_sub e (mem_image_of_mem e h)
  have B := stays v.off (i n)
  exact Filter.Eventually.self_of_nhds B (u _ n fun y => y.2 (mem_image_of_mem e h))

end
end Tame.Cut
end

/-! ## Intrexagon.SlopeBands -/
section

/-! # Twisted wall coordinates on subintervals of a full turn -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u v z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {e h : Plane → R3} {k l : ℝ} {p : R3}

def twistMap (F : Domain → R3) (m : ℤ) (x : R3) :=
  angles F (azimuth x.2,modOne x.1 + m • azimuth x.2)

abbrev band (a b : ℝ) := Icc a b ×ˢ Poly.edge
abbrev wallBand (F : Domain → R3) (m : ℤ) (a b : ℝ) := twistMap F m '' band a b
abbrev wallLoop (F : Domain → R3) (m : ℤ) (a : ℝ) := (fun z => twistMap F m (a,z)) '' Poly.edge

theorem band_compact (a b) : IsCompact (band a b) :=
  isCompact_Icc.prod (isCompact_range rim_cont)
theorem band_conn (a b) : IsPreconnected (band a b) :=
  isPreconnected_Icc.prod (isPreconnected_range rim_cont)
theorem azimuth_rim (i : z ∈ Poly.edge) : rim (azimuth z) = z := by
  obtain ⟨s,rfl⟩ := i
  rw [azimuth_unit]

theorem twist_rim (F m k s) :
    twistMap F m (k,rim s) = F (s,rim (modOne k + m • s)) := by
  simp [twistMap,azimuth_unit,angles]

theorem twist_zero (F m s) :
    twistMap F m (0,rim s) = slope F m s := by rw [twist_rim,modOne_zero,zero_add]; rfl

theorem Lining.twist_eq (t : Lining F) (i : u ∈ Poly.edge) (j : v ∈ Poly.edge)
    (eq : twistMap F m (a,u) = twistMap F m (b,v)) :
    modOne a = modOne b ∧ u = v := by
  have w := t.param.injective eq
  have e : azimuth u = azimuth v := congrArg Prod.fst w
  have k : modOne a + m • azimuth u = modOne b + m • azimuth v := congrArg Prod.snd w
  rw [e] at k
  exact ⟨add_right_cancel k,(azimuth_rim i).symm.trans ((congrArg rim e).trans (azimuth_rim j))⟩

theorem Lining.twist_inj (t : Lining F) (b₀ : b < a+1) : InjOn (twistMap F m) (band a b) := by
  intro x i y j e
  obtain ⟨s,r⟩ := t.twist_eq i.2 j.2 e
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ))
    ⟨i.1.1,i.1.2.trans_lt b₀⟩ ⟨j.1.1,j.1.2.trans_lt b₀⟩).mp s) r

theorem Lining.twist_cont (t : Lining F) : ContinuousOn (twistMap F m) (band a b) := by
  have c : ContinuousOn (fun x => azimuth x.2) (band a b) :=
    azimuth_cont.comp continuous_snd.continuousOn (fun x i =>
      show 0 < ‖x.2‖ by rw [edge_iff.mp i.2]; exact one_pos)
  exact t.param.continuous.comp_continuousOn
    (c.prodMk ((modOne_cont.comp continuous_fst).continuousOn.add ((continuous_const_smul m).comp_continuousOn c)))

theorem real_azimuth : ∃ g, Form Poly.edge g ∧ ∀ z ∈ Poly.edge, modOne (g z) = azimuth z := by
  exact ⟨squareRead,squareRead_form _,fun x h =>
    rim_inj ((squareRead_rim (edge_iff.mp h)).trans (azimuth_rim h).symm)⟩

theorem Lining.twist_form (t : Lining F) : Form (band a b) (twistMap F m) := by
  obtain ⟨g,h,l⟩ := real_azimuth
  have z := Writes.ident (band a b) id
  have p : Form (band a b) (fun x => g x.2) := h.comp z.snd (fun x i => i.2)
  apply (t.pl.angle p (z.fst.add (p.mul (m:ℝ))) (band_compact _ _)).congr
  intro x i
  simp only [id_eq,modOne_add,modOne_zmul,l _ i.2,twistMap]

theorem twist_skin (F m x) : twistMap F m x ∈ F '' skin :=
  mem_image_of_mem F (show (azimuth x.2,rim (modOne x.1 + m • azimuth x.2)) ∈ skin from rim_norm _)

end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeDisk -/
section

/-! # Boundary and disjointness of disks with longitude slope -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {z : Plane} {s t : T} {a b : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}

structure ProperDisk (F : Domain → R3) (m : ℤ) (a : ℝ) (d : Plane → R3) : Prop extends Disk d where
  rim_eq : ∀ z ∈ Poly.edge, d z = twistMap F m (a,z)
  out : Disjoint (face d) (F '' Tube)

theorem slope_disk (D : SlopeSquare F m) : ProperDisk F m 0 D.d := by
  refine ⟨⟨D.cont,D.inj,formulas_iff.mp D.form⟩,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    rw [twist_zero,D.edge]
  apply disjoint_left.mpr
  rintro _ ⟨x,i,rfl⟩
  exact D.inside _ (inner_iff.mp i)

theorem ProperDisk.boundary (p : ProperDisk F m a d) : seam d = wallLoop F m a := by
  rw [seam,range_comp]
  exact EqOn.image_eq (show EqOn d (fun z => twistMap F m (a,z)) Poly.edge from fun _ h => p.rim_eq _ h)

theorem wallLoop_skin : wallLoop F m a ⊆ F '' skin :=
  image_subset_iff.mpr fun _ _ => twist_skin _ _ _

theorem wallLoop_band (l : k ∈ Icc a b) : wallLoop F m k ⊆ wallBand F m a b := by
  rintro _ ⟨x,i,rfl⟩
  exact ⟨(k,x),⟨l,i⟩,rfl⟩

theorem wallBand_skin : wallBand F m a b ⊆ F '' skin :=
  image_subset_iff.mpr fun _ _ => twist_skin _ _ _

theorem ProperDisk.touch (p : ProperDisk F m a d) : panel d ∩ F '' Tube = wallLoop F m a := by
  rw [← p.boundary,panel,Disk.split,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp p.out,empty_union]
  exact inter_eq_self_of_subset_left
    (show seam d ⊆ F '' Tube by rw [p.boundary]; exact wallLoop_skin.trans (image_mono skin_tube))

theorem ProperDisk.foreign (p : ProperDisk F m a d) (t : Lining F) :
    Disjoint (F '' OpenTube) (panel d) := by
  apply disjoint_left.mpr
  intro y i j
  exact disjoint_left.mp t.split.miss i
    (wallLoop_skin (p.touch.subset ⟨j,image_mono open_tube i⟩))

theorem Lining.band_away (t : Lining F) (n : b < a+1) (i : a ≤ k) (l : k < b) :
    Disjoint (wallBand F m a k) (wallLoop F m b) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨s,x⟩,⟨⟨h,p⟩,q⟩,rfl⟩ ⟨y,j,e⟩
  have w := t.twist_inj (m:=m) n
    (show (s,x) ∈ band a b from ⟨⟨h,p.trans l.le⟩,q⟩)
    (show (b,y) ∈ band a b from ⟨⟨i.trans l.le,le_rfl⟩,j⟩) e.symm
  exact (lt_of_le_of_lt p l).ne (congrArg Prod.fst w)

end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeStrip -/
section

/-! # A PL rectangle with its two short sides identified -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u v z : Plane} {t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
open Square

def sweep (r : ℝ) (z : Plane) : R3 := (r * (2*‖z‖-1),annDir z)

theorem sweep_pl (r) : Form Hole.band (sweep r) := by
  have q := Writes.ident Hole.band id
  exact (((q.norm2.mul 2).sub (Writes.const _ _ 1)).mul r).prod (dir_form q)

theorem sweep_edge (r) (i : z ∈ Poly.edge) : sweep r z = (r,z) := by
  simp only [sweep,annDir_one (edge_iff.mp i),edge_iff.mp i]
  congr 1
  ring

theorem sweep_half (r) (h : ‖z‖ = 1/2) :
    sweep r z = (0,(2:ℝ) • z) := by
  rw [sweep,annDir_half h,h]
  congr 1
  ring

theorem sweep_fit (i : 0 < r) : Fit (sweep r) Hole.band (band 0 r) := by
  have c : Continuous (sweep r) :=
    (continuous_const.mul ((continuous_const.mul continuous_norm).sub continuous_const)).prodMk annDir_cont
  refine ⟨c.continuousOn,?_,?_,?_⟩
  · intro x m
    exact ⟨⟨mul_nonneg i.le (by linarith [m.1]),
      mul_le_of_le_one_right i.le (by linarith [m.2])⟩,Hole.dir_edge m⟩
  · intro x a y b e
    have h : r*(2*‖x‖-1) = r*(2*‖y‖-1) := congrArg Prod.fst e
    have n : ‖x‖ = ‖y‖ := by linarith [mul_left_cancel₀ i.ne' h]
    exact annDir_inj n (congrArg (Prod.snd : R3 → Plane) e)
  rintro ⟨t,y⟩ ⟨⟨a,b⟩,m⟩
  let k := (t/r+1)/2
  have j : 1/2 ≤ k := by unfold k; linarith [div_nonneg a i.le]
  have l : k ≤ 1 := by unfold k; linarith [(div_le_one i).mpr b]
  obtain ⟨v,w⟩ := radial_spec j l m
  exact ⟨_,⟨j.trans_eq v.symm,v.trans_le l⟩,
    Prod.ext (show r*(2*‖radial k y‖-1) = t by
      rw [v]; dsimp [k]; field_simp; ring) w⟩

theorem double_fit : Fit (fun x : Plane => (2:ℝ) • x) Hole.core slab := by
  refine ⟨(continuous_const_smul _).continuousOn,(fun _ m => Hole.core_double m),
    (fun _ _ _ _ e => (smul_right_inj (by norm_num : (2:ℝ) ≠ 0)).mp e),?_⟩
  exact fun x m => ⟨half x,half_in m,double_half x⟩

theorem Lining.band_fit (t : Lining F) (n : b < a+1) :
    Fit (twistMap F m) (band a b) (wallBand F m a b) :=
  Fit.inclusion t.twist_cont (t.twist_inj n)

theorem ProperDisk.attach (p : ProperDisk F m 0 d) (t : Lining F)
    (i : 0 < r) (l : r < 1) :
    ∃ e, Disk e ∧ panel e = panel d ∪ wallBand F m 0 r ∧
      (∀ z ∈ Poly.edge, e z = twistMap F m (r,z)) := by
  have a : Fit (d ∘ fun x : Plane => (2:ℝ) • x) Hole.core (panel d) :=
    (Fit.inclusion p.cont p.inj).comp double_fit
  have b := (t.band_fit (m:=m) (a:=0) (by simpa using l)).comp (sweep_fit i)
  have v : EqOn (d ∘ fun x : Plane => (2:ℝ) • x) (twistMap F m ∘ sweep r) (Hole.core ∩ Hole.band) := by
    intro x n
    have h := le_antisymm n.1 n.2.1
    rw [comp_apply,comp_apply,sweep_half _ h,p.rim_eq _ (by rw [← annDir_half h]; exact Hole.dir_edge n.2)]
  have j : panel d ∩ wallBand F m 0 r ⊆
      (d ∘ fun x : Plane => (2:ℝ) • x) '' (Hole.core ∩ Hole.band) := by
    intro y n
    obtain ⟨z,g,rfl⟩ := p.touch.subset ⟨n.1,image_mono skin_tube (wallBand_skin n.2)⟩
    have h : ‖half z‖ = 1/2 := by rw [half_norm,edge_iff.mp g]
    exact ⟨half z,⟨h.le,h.ge,by rw [h]; norm_num⟩,by rw [comp_apply,double_half,p.rim_eq _ g]⟩
  obtain ⟨e,k,u,w⟩ := a.glue b (isClosed_le continuous_norm continuous_const)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) v j
  rw [← Hole.core_cover] at k
  refine ⟨e,⟨k.cont,k.inj,?_⟩,k.image,?_⟩
  · rw [Hole.core_cover]
    exact (p.pl.comp ((Writes.ident _ id).smul (2:ℝ)) double_fit.maps).congr u.symm |>.join
      ((t.twist_form.comp (sweep_pl r) (sweep_fit i).maps).congr w.symm)
  intro z m
  rw [w (show z ∈ Hole.band by rw [Hole.band,mem_ofPred_eq,edge_iff.mp m]; norm_num),
    comp_apply,sweep_edge _ m]

end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeParallel -/
section

/-! # Disjoint proper disks a half turn apart -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}

theorem ProperDisk.separate (p : ProperDisk F m 0 d) (t : Lining F)
    (i : 0 ≤ a) (j : a < b) (k : b < 1) :
    Disjoint (panel d ∪ wallBand F m 0 a) (wallLoop F m b) := by
  have h := t.band_away (m:=m) (a:=0) (by simpa using k) i j
  refine disjoint_union_left.mpr ⟨?_,h⟩
  apply disjoint_left.mpr
  intro y r n
  exact disjoint_left.mp h (wallLoop_band (left_mem_Icc.mpr i)
    (p.touch.subset ⟨r,image_mono skin_tube (wallLoop_skin n)⟩)) n

theorem ProperDisk.parallel (p : ProperDisk F m 0 d) (t : Lining F) :
    ∃ e, ProperDisk F m (1/2) e ∧ Disjoint (panel d) (panel e) := by
  obtain ⟨h,H,A,B⟩ := p.attach t (r:=3/4) (by norm_num) (by norm_num)
  obtain ⟨l,L,C,D⟩ := p.attach t (r:=1/2) (by norm_num) (by norm_num)
  have x : seam h = wallLoop F m (3/4) := by
    rw [seam,range_comp]; exact EqOn.image_eq (show EqOn h
      (fun z => twistMap F m (3/4,z)) Poly.edge from fun _ m => B _ m)
  have a : panel l ⊆ face h := by
    rw [C]
    have s : wallBand F m 0 (1/2) ⊆ wallBand F m 0 (3/4) :=
      image_mono (prod_mono (Icc_subset_Icc le_rfl (by norm_num)) Subset.rfl)
    have z := (union_subset_union_right (panel d) s).trans A.symm.subset
    intro y i
    refine ((Disk.split h).subset (z i)).resolve_right ?_
    rw [← show seam h = range (h ∘ rim) from rfl,x]
    exact disjoint_left.mp (p.separate t (by norm_num) (by norm_num) (by norm_num)) i
  have b : IsPreconnected (panel l ∩ closure (F '' OpenTube)) := by
    rw [C,t.closure_eq,union_inter_distrib_right,p.touch,
      inter_eq_self_of_subset_left (wallBand_skin.trans (image_mono skin_tube)),
      union_eq_self_of_subset_left (wallLoop_band (left_mem_Icc.mpr (by norm_num)))]
    exact (band_conn _ _).image _ t.twist_cont
  have c : Disjoint (F '' OpenTube) (panel h) := by
    rw [A]
    exact disjoint_union_right.mpr ⟨p.foreign t,t.split.miss.mono_right wallBand_skin⟩
  obtain ⟨e,q,y,z⟩ := parallel_disk H L a t.split b c
  rw [t.closure_eq] at z
  have j : ProperDisk F m (1/2) e :=
    ⟨q,fun u i => (y i).trans (D _ i),z.mono_right subset_union_right⟩
  refine ⟨e,j,?_⟩
  change Disjoint (panel d) (e '' slab)
  rw [Disk.split,disjoint_union_right]
  refine ⟨z.symm.mono_left ((subset_union_left.trans A.symm.subset).trans subset_union_left),?_⟩
  change Disjoint _ (seam e)
  rw [j.boundary]
  exact (p.separate t (a:=0) (b:=1/2) le_rfl (by norm_num) (by norm_num)).mono_left subset_union_left

end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeCaps -/
section

/-! # Extending a PL parametrization of the lateral face across two disks -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {X Y : Set R3} {x y : R3} {u v z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
variable {f g : R3 → R3}

abbrev lid (a : ℝ) := {a} ×ˢ slab

theorem lid_closed (a) : IsClosed (lid a) := isClosed_singleton.prod slab_compact.isClosed

theorem flank_compact : IsCompact flank := (isCompact_closedBall (0:R3) 1).inter_right
  (isClosed_eq continuous_snd.norm continuous_const)

theorem flank_mem (k : |a| = 1) (i : z ∈ Poly.edge) : (a,z) ∈ flank :=
  ⟨box_iff.mpr ⟨abs_le.mp k.le,rim_subset_slab i⟩,edge_iff.mp i⟩

theorem faces : cube = flank ∪ lid 1 ∪ lid (-1) := by
  refine Subset.antisymm ?_ (union_subset (union_subset flank_cube ?_) ?_)
  · intro x m
    have u := cube_box m
    have n := (box_iff.mp u).2
    have h := cube_iff.mp m
    rw [Prod.norm_def,Real.norm_eq_abs] at h
    rcases max_choice |x.1| ‖x.2‖ with i|i
    · rcases (abs_eq one_pos.le).mp (i.symm.trans h) with t|t
      · exact Or.inl (Or.inr ⟨t,n⟩)
      exact Or.inr ⟨t,n⟩
    exact Or.inl (Or.inl ⟨u,i.symm.trans h⟩)
  · rintro ⟨a,z⟩ ⟨h,i⟩
    change a = 1 at h
    subst a
    exact top_mem i
  rintro ⟨a,z⟩ ⟨h,i⟩
  change a = -1 at h
  subst a
  exact bottom_mem i

theorem fit_lid (p : Disk d) (a) : Fit (d ∘ Prod.snd) (lid a) (panel d) := by
  have l : Fit (@Prod.snd ℝ Plane) (lid a) slab :=
    ⟨continuous_snd.continuousOn,fun _ h => h.2,
      (fun _ h _ j e => Prod.ext ((show _ = a from h.1).trans (Eq.symm j.1)) e),
      fun z m => ⟨(a,z),⟨rfl,m⟩,rfl⟩⟩
  exact (Fit.inclusion p.cont p.inj).comp l

theorem glue_lid (c : Fit f X Y) (w : Form X f) (p : Disk d) (o : IsClosed X)
    (j : ∀ z ∈ Poly.edge, (a,z) ∈ X) (k : ∀ z, (a,z) ∈ X → z ∈ Poly.edge)
    (e : ∀ z ∈ Poly.edge, f (a,z) = d z) (n : Disjoint Y (face d)) :
    ∃ g, Fit g (X ∪ lid a) (Y ∪ panel d) ∧ Form (X ∪ lid a) g ∧
      EqOn g f X ∧ ∀ z ∈ slab, g (a,z) = d z := by
  have u : EqOn f (d ∘ Prod.snd) (X ∩ lid a) := by
    rintro ⟨b,z⟩ ⟨i,r,h⟩
    change b = a at r
    subst b
    exact e z (k _ i)
  have t : Y ∩ panel d ⊆ f '' (X ∩ lid a) := by
    rintro y ⟨i,b⟩
    obtain ⟨z,rfl⟩ := ((Disk.split d).subset b).resolve_left (disjoint_left.mp n i)
    exact ⟨(a,rim z),⟨j _ (mem_range_self z),rfl,(rim_norm z).le⟩,e _ (mem_range_self z)⟩
  obtain ⟨g,v,h,b⟩ := c.glue (fit_lid p a) o (lid_closed a) u t
  exact ⟨g,v,(w.congr h.symm).join
    ((p.pl.comp (Writes.ident (lid a) id).snd (fun _ m => m.2)).congr b.symm),
    h,fun _ m => b ⟨rfl,m⟩⟩

theorem close_flank (c : Fit f flank Y) (w : Form flank f) (p : Disk d) (q : Disk e)
    (l : ∀ z ∈ Poly.edge, f (1,z) = d z) (r : ∀ z ∈ Poly.edge, f (-1,z) = e z)
    (n : Disjoint Y (face d)) (o : Disjoint Y (face e)) (v : Disjoint (panel d) (panel e)) :
    ∃ g, Param g (Y ∪ (panel d ∪ panel e)) ∧ EqOn g f flank ∧
      (∀ z ∈ slab, g (1,z) = d z) ∧ (∀ z ∈ slab, g (-1,z) = e z) := by
  have i : |(-1:ℝ)| = 1 := by norm_num
  obtain ⟨h,a,b,t,u⟩ := glue_lid c w p flank_compact.isClosed
    (fun _ m => flank_mem abs_one m) (fun _ m => edge_iff.mpr m.2) l n
  obtain ⟨g,s,k,y,z⟩ := glue_lid a b q (flank_compact.isClosed.union (lid_closed 1))
    (fun _ m => Or.inl (flank_mem i m))
    (fun z m => edge_iff.mpr (m.resolve_right (fun j => by
      have : (-1:ℝ) = 1 := j.1; norm_num at this)).2)
    (fun _ m => (t (flank_mem i m)).trans (r _ m))
    (disjoint_union_left.mpr ⟨o,v.mono_right (face_sub _)⟩)
  rw [← faces,union_assoc] at s
  rw [← faces] at k
  exact ⟨g,⟨s.cont,s.inj,k,s.image⟩,(y.mono subset_union_left).trans t,
    fun z m => (y (Or.inr (show (1,z) ∈ lid 1 from ⟨rfl,m⟩))).trans (u _ m),z⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeBoundary -/
section

/-! # The boundary map exchanges meridian and twisted longitude -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x : R3} {v z : Plane} {s t : T} {a b : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {e h : Plane → R3} {l : ℝ} {p q : R3}

def exchange (F : Domain → R3) (m : ℤ) (p : Domain) : R3 :=
  F (azimuth p.2,rim (p.1 + m • azimuth p.2))

theorem exchange_rim (F m s t) :
    exchange F m (s,rim t) = F (t,rim (s + m • t)) := by simp [exchange,azimuth_unit]

theorem exchange_sub : MapsTo (exchange F m) skin (F '' skin) :=
  fun _ _ => mem_image_of_mem F (show (_,rim _) ∈ skin from rim_norm _)

theorem exchange_full (F m) : exchange F m '' skin = F '' skin := by
  refine Subset.antisymm (image_subset_iff.mpr exchange_sub) ?_
  rw [← angles_range]
  rintro _ ⟨⟨s,t⟩,rfl⟩
  exact ⟨(t-m • s,rim s),rim_norm _,by rw [exchange_rim,sub_add_cancel]; rfl⟩

theorem Lining.exchange_inj (t : Lining F) : InjOn (exchange F m) skin := by
  intro p i q j e
  have v := t.inj (rim_norm _).le (rim_norm _).le e
  have a : azimuth p.2 = azimuth q.2 := congrArg (Prod.fst : Domain → T) v
  have b : p.1 + m • azimuth p.2 = q.1 + m • azimuth q.2 :=
    rim_inj (congrArg (Prod.snd : Domain → Plane) v)
  rw [a] at b
  exact Prod.ext (add_right_cancel b)
    ((azimuth_rim (edge_iff.mpr i)).symm.trans ((congrArg rim a).trans (azimuth_rim (edge_iff.mpr j))))

abbrev firstBand (F : Domain → R3) (m : ℤ) := exchange F m ∘ east
abbrev secondBand (F : Domain → R3) (m : ℤ) := exchange F m ∘ west

theorem east_form : Form flank (fun x => ((1-x.1)/4,x.2) : R3 → R3) := by
  have z := Writes.ident flank id
  exact (((Writes.const _ id (1:ℝ)).sub z.fst).mul (1/4)).prod z.snd |>.congr
    fun x _ => Prod.ext (by dsimp; ring) rfl

theorem west_form : Form flank (fun x => ((3+x.1)/4,x.2) : R3 → R3) := by
  have z := Writes.ident flank id
  exact (((Writes.const _ id (3:ℝ)).add z.fst).mul (1/4)).prod z.snd |>.congr
    fun x _ => Prod.ext (by dsimp; ring) rfl

theorem Lining.firstBand_form (t : Lining F) :
    Form flank (firstBand F m) ∧ ContinuousOn (firstBand F m) flank := by
  let j (x : R3) := ((1-x.1)/4,x.2)
  have c : Continuous j := by unfold j; fun_prop
  have i : MapsTo j flank (band 0 (1/2)) := by
    rintro x ⟨a,b⟩
    obtain ⟨⟨l,h⟩,_⟩ := box_iff.mp a
    exact ⟨⟨by dsimp [j]; linarith,by dsimp [j]; linarith⟩,edge_iff.mpr b⟩
  have e : firstBand F m = twistMap F m ∘ j := rfl
  rw [e]
  exact ⟨(t.twist_form (m:=m)).comp east_form i,(t.twist_cont (m:=m)).comp c.continuousOn i⟩

theorem Lining.secondBand_form (t : Lining F) :
    Form flank (secondBand F m) ∧ ContinuousOn (secondBand F m) flank := by
  let j (x : R3) := ((3+x.1)/4,x.2)
  have c : Continuous j := by unfold j; fun_prop
  have i : MapsTo j flank (band (1/2) 1) := by
    rintro x ⟨a,b⟩
    obtain ⟨⟨l,h⟩,_⟩ := box_iff.mp a
    exact ⟨⟨by dsimp [j]; linarith,by dsimp [j]; linarith⟩,edge_iff.mpr b⟩
  have e : secondBand F m = twistMap F m ∘ j := rfl
  rw [e]
  exact ⟨(t.twist_form (m:=m)).comp west_form i,(t.twist_cont (m:=m)).comp c.continuousOn i⟩

theorem Lining.firstBand_fit (t : Lining F) : Fit (firstBand F m) flank (firstBand F m '' flank) :=
  Fit.inclusion t.firstBand_form.2
    (t.exchange_inj.comp (east_fit.inj.mono (fun _ h => h.1)) (fun _ h => h.2))

theorem Lining.secondBand_fit (t : Lining F) : Fit (secondBand F m) flank (secondBand F m '' flank) :=
  Fit.inclusion t.secondBand_form.2
    (t.exchange_inj.comp (west_fit.inj.mono (fun _ h => h.1)) (fun _ h => h.2))

end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeSeam -/
section

/-! # The two bands meet precisely along the disk boundaries -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u z : Plane} {s t : T} {a b : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k : ℝ}
variable {f : R3 → R3}

abbrev front (F : Domain → R3) (m : ℤ) := firstBand F m '' flank
abbrev rear (F : Domain → R3) (m : ℤ) := secondBand F m '' flank
abbrev lids (d e : Plane → R3) := panel d ∪ panel e

theorem front_rear (F m) : front F m ∪ rear F m = F '' skin := by
  rw [front,rear,firstBand,secondBand,image_comp,image_comp,← image_union,← sides,exchange_full]

structure Parallel (F : Domain → R3) (m : ℤ) (d e : Plane → R3) : Prop where
  lining : Lining F
  first : ProperDisk F m 0 d
  second : ProperDisk F m (1/2) e
  sep : Disjoint (panel d) (panel e)

namespace Parallel
variable (j : Parallel F m d e)
include j

theorem top (i : z ∈ Poly.edge) :
    firstBand F m (1,z) = d z ∧ secondBand F m (1,z) = d z := by
  have a : firstBand F m (1,z) = d z := by
    rw [j.first.rim_eq _ i]
    change twistMap F m ((1-1)/4,z) = _
    norm_num
  exact ⟨a,(congrArg (exchange F m) (shared abs_one z).symm).trans a⟩

theorem bottom (i : z ∈ Poly.edge) :
    firstBand F m (-1,z) = e z ∧ secondBand F m (-1,z) = e z := by
  have a : firstBand F m (-1,z) = e z := by
    rw [j.second.rim_eq _ i]
    change twistMap F m ((1- -1)/4,z) = _
    norm_num
  exact ⟨a,(congrArg (exchange F m) (shared (by norm_num : |(-1:ℝ)| = 1) z).symm).trans a⟩

theorem seams : front F m ∩ rear F m = seam d ∪ seam e := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,i,rfl⟩,⟨y,h,k⟩⟩
    obtain ⟨_,t⟩ := ends_only i.1 h.1 (j.lining.exchange_inj i.2 h.2 k.symm)
    obtain ⟨z,m,rfl|rfl⟩ := box_ends i.1 t
    · have u := edge_iff.mpr (show ‖z‖ = 1 from i.2)
      rw [(j.top u).1]
      exact Or.inl (by rw [seam,range_comp]; exact mem_image_of_mem _ u)
    have u := edge_iff.mpr (show ‖z‖ = 1 from i.2)
    rw [(j.bottom u).1]
    exact Or.inr (by rw [seam,range_comp]; exact mem_image_of_mem _ u)
  rintro _ (⟨s,rfl⟩|⟨s,rfl⟩)
  · have h := flank_mem abs_one (mem_range_self (f:=rim) s)
    obtain ⟨a,b⟩ := j.top (mem_range_self s)
    exact ⟨⟨_,h,a⟩,⟨_,h,b⟩⟩
  have h := flank_mem (by norm_num : |(-1:ℝ)| = 1) (mem_range_self (f:=rim) s)
  obtain ⟨a,b⟩ := j.bottom (mem_range_self s)
  exact ⟨⟨_,h,a⟩,⟨_,h,b⟩⟩

end Parallel
end
end Tame.Subdivision
end

/-! ## Intrexagon.BankCompact -/
section

/-! # Compactifying the unbounded side of a surface -/
namespace Tame.Banks
open Set Function Topology Filter Metric Sides
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S U V A B W : Set X} {x : X} {f : X → ℝ}

theorem LocalSide.near_eq (p : LocalSide U x) (t : ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ U) :
    LocalSide V x := by
  intro D m
  obtain ⟨B,g,c,h⟩ := p _ (inter_mem m t)
  obtain ⟨L,i,k⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  refine ⟨B,fun _ b => ⟨(g b).1.1,(g b).1.2.mpr (g b).2⟩,c,
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_,inter_mem i t,?_⟩⟩
  exact fun _ w => k ⟨w.1.1,w.1.2.mp w.2⟩

theorem Split.compactify [T2Space Y] [PreconnectedSpace Y] {j : X → Y}
    (p : Split S U V) (o : IsOpenEmbedding j) (c : IsCompact (closure U))
    (s : IsConnected S) : Split (j '' S) (j '' U) (j '' closure U)ᶜ := by
  let R := (j '' closure U)ᶜ
  have r : IsOpen R := (c.image o.continuous).isClosed.isOpen_compl
  have e : closure (j '' U) = j '' closure U := Subset.antisymm
    (closure_minimal (image_mono subset_closure) (c.image o.continuous).isClosed)
    (o.continuous.continuousOn.image_closure)
  have w : j '' V ⊆ R := by
    intro y h k
    obtain ⟨x,l,rfl⟩ := h
    exact p.opposite.subset (o.injective.mem_set_image.mp k) l
  have q : Bank (j '' S) (j '' U) := by
    refine ⟨o.isOpenMap _ p.left.opened,p.left.connected.image _ o.continuous.continuousOn,
      by rw [e,p.left.edge,image_union],?_⟩
    rintro _ ⟨x,i,rfl⟩
    exact (p.left.near x i).image o
  have d : Disjoint (j '' U) R :=
    disjoint_left.mpr fun _ h n => n (image_mono subset_closure h)
  have g : Disjoint R (j '' S) :=
    disjoint_left.mpr fun _ h n => h (image_mono p.left.limit n)
  have b : (j '' S)ᶜ = j '' U ∪ R := by
    refine Subset.antisymm ?_ (union_subset
      (disjoint_image_of_injective o.injective p.miss).subset_compl_right g.subset_compl_right)
    intro y i
    by_cases n : y ∈ j '' closure U
    · rw [p.left.edge,image_union] at n
      exact Or.inl (n.resolve_right i)
    exact Or.inr n
  have a : closure R = R ∪ j '' S := by
    refine Subset.antisymm ?_ (union_subset subset_closure ?_)
    · intro y i
      refine or_iff_not_imp_right.mpr fun n => (b.subset n).resolve_left ?_
      intro v
      obtain ⟨_,u,t⟩ := mem_closure_iff_nhds.mp i _ (q.opened.mem_nhds v)
      exact disjoint_left.mp d u t
    exact (image_mono p.right.limit).trans (o.continuous.continuousOn.image_closure.trans (closure_mono w))
  have l : ∀ x ∈ j '' S, LocalSide R x := by
    rintro _ ⟨x,h,rfl⟩
    apply ((p.right.near _ h).image o).near_eq
    filter_upwards [o.isOpen_range.mem_nhds (mem_range_self x)] with y m
    obtain ⟨x,rfl⟩ := m
    unfold R
    rw [mem_compl_iff,o.injective.mem_set_image,o.injective.mem_set_image,p.opposite]
    simp
  exact ⟨q,⟨r,connected_of_near (s.image _ o.continuous.continuousOn) r a g l,a,l⟩,d,b⟩

end
end Tame.Banks
end

/-! ## Intrexagon.SlopeSpheres -/
section

/-! # The two spheres and their common part -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {X S : Set R3} {x y : R3} {u v z : Plane} {t : T} {a : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {l : ℝ}
variable {f g : R3 → R3}
abbrev up (S : Set R3) := OnePoint.some '' S
abbrev inside (F : Domain → R3) := up (F '' OpenTube)
abbrev beyond (F : Domain → R3) := (up (F '' Tube))ᶜ

theorem Lining.compact_split (t : Lining F) :
    Split (up (F '' skin)) (inside F) (beyond F) := by
  have h := t.split.compactify OnePoint.isOpenEmbedding_coe
    (by rw [t.closure_eq]; exact compact_tube.image_of_continuousOn t.cont)
    (by rw [← angles_range]; exact isConnected_range t.param.continuous)
  rw [t.closure_eq] at h
  exact h

def Caps (f : R3 → R3) (d e : Plane → R3) :=
  ∃ g, Param g (f '' flank ∪ lids d e) ∧ EqOn g f flank ∧
    (∀ z ∈ slab, g (1,z) = d z) ∧ (∀ z ∈ slab, g (-1,z) = e z)

theorem flank_mid : ((0,rim 0):R3) ∈ flank :=
  ⟨box_iff.mpr ⟨by norm_num,(rim_norm _).le⟩,rim_norm _⟩

theorem Lining.mid_exclusive (t : Lining F) (m : ℤ) :
    (front F m \ rear F m).Nonempty ∧ (rear F m \ front F m).Nonempty := by
  refine ⟨⟨_,mem_image_of_mem (firstBand F m) flank_mid,?_⟩,
    ⟨_,mem_image_of_mem (secondBand F m) flank_mid,?_⟩⟩
  · rintro ⟨y,i,h⟩
    have v := (ends_only flank_mid.1 i.1 (t.exchange_inj (m:=m) flank_mid.2 i.2 h.symm)).2
    norm_num at v
  rintro ⟨x,i,h⟩
  obtain ⟨u,v⟩ := ends_only i.1 flank_mid.1 (t.exchange_inj (m:=m) i.2 flank_mid.2 h)
  rw [u] at v
  norm_num at v

theorem front_skin : front F m ⊆ F '' skin := subset_union_left.trans (front_rear F m).subset
theorem rear_skin : rear F m ⊆ F '' skin := subset_union_right.trans (front_rear F m).subset

namespace Parallel
variable (j : Parallel F m d e)
include j

theorem first_caps : Caps (firstBand F m) d e :=
  close_flank j.lining.firstBand_fit j.lining.firstBand_form.1
    j.first.toDisk j.second.toDisk (fun _ i => (j.top i).1) (fun _ i => (j.bottom i).1)
    (j.first.out.symm.mono_left (front_skin.trans (image_mono skin_tube)))
    (j.second.out.symm.mono_left (front_skin.trans (image_mono skin_tube))) j.sep

theorem second_caps : Caps (secondBand F m) d e :=
  close_flank j.lining.secondBand_fit j.lining.secondBand_form.1
    j.first.toDisk j.second.toDisk (fun _ i => (j.top i).2) (fun _ i => (j.bottom i).2)
    (j.first.out.symm.mono_left (rear_skin.trans (image_mono skin_tube)))
    (j.second.out.symm.mono_left (rear_skin.trans (image_mono skin_tube))) j.sep

theorem overlap (v : X ⊆ F '' skin) (l : front F m ∩ rear F m ⊆ X) :
    X ∩ lids d e = front F m ∩ rear F m := by
  have a : lids d e ∩ F '' Tube = front F m ∩ rear F m := by
    rw [lids,union_inter_distrib_right,j.first.touch,j.second.touch,
      j.seams,j.first.boundary,j.second.boundary]
  exact Subset.antisymm (fun _ i => a.subset ⟨i.2,image_mono skin_tube (v i.1)⟩)
    (fun _ i => ⟨l i,(a.symm.subset i).1⟩)

theorem avoids (v : X ⊆ F '' skin) :
    Disjoint (F '' OpenTube) (X ∪ lids d e) :=
  disjoint_union_right.mpr ⟨j.lining.split.miss.mono_right v,disjoint_union_right.mpr
    ⟨j.first.foreign j.lining,j.second.foreign j.lining⟩⟩

end Parallel
end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeCut -/
section

/-! # Cutting the exterior into balls with the two prescribed disk faces -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {E : Sphere ≃ₜ World} {F G : Domain → R3} {x y : R3} {u v z : Plane} {s t : T}
  {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
variable {f g : R3 → R3}
variable {O A B P Q : Set World}

theorem Caps.split (p : Caps f d e) (s : IsPreconnected O)
    (n : Disjoint O (up (f '' flank ∪ lids d e))) :
    ∃ A B, Split (up (f '' flank) ∪ up (lids d e)) A B ∧ O ⊆ B := by
  obtain ⟨g,m,_⟩ := p
  have u := standard_round m.round
  obtain ⟨A,B,t⟩ := u.split
  rw [up,up,← image_union]
  rcases t.either s n with a|a
  · exact ⟨_,_,t.swap,a⟩
  exact ⟨_,_,t,a⟩

theorem Parallel.cut (j : Parallel F m d e) :
    ∃ A B P Q, Banks.Cut (up (front F m)) (up (rear F m)) (up (lids d e))
      (beyond F) (inside F) A P B Q := by
  have k := j.lining.compact_split
  have o := k.left.connected
  obtain ⟨A,P,a,h⟩ := j.first_caps.split o
    (disjoint_image_of_injective OnePoint.coe_injective (j.avoids front_skin))
  obtain ⟨B,Q,b,l⟩ := j.second_caps.split o
    (disjoint_image_of_injective OnePoint.coe_injective (j.avoids rear_skin))
  have v : IsCompact (front F m) := j.lining.firstBand_fit.compact flank_compact
  have w : IsCompact (rear F m) := j.lining.secondBand_fit.compact flank_compact
  have q := j.first.compact.union j.second.compact
  have x := j.lining.mid_exclusive m
  refine ⟨A,B,P,Q,(v.image OnePoint.continuous_coe).isClosed,(w.image OnePoint.continuous_coe).isClosed,
    (q.image OnePoint.continuous_coe).isClosed,?_,?_,?_,a,b,h,l,?_,?_⟩
  · rw [up,up,up,← image_inter OnePoint.coe_injective,← image_inter OnePoint.coe_injective,
      j.overlap front_skin inter_subset_left]
  · rw [up,up,up,← image_inter OnePoint.coe_injective,← image_inter OnePoint.coe_injective,
      j.overlap rear_skin inter_subset_right,inter_comm]
  · rw [up,up,← image_union,front_rear]
    exact k.swap
  · obtain ⟨y,m,n⟩ := x.1
    exact ⟨_,mem_image_of_mem _ m,fun b => n (OnePoint.coe_injective.mem_set_image.mp b)⟩
  obtain ⟨y,m,n⟩ := x.2
  exact ⟨_,mem_image_of_mem _ m,fun b => n (OnePoint.coe_injective.mem_set_image.mp b)⟩

structure Block (f : R3 → R3) (d e : Plane → R3) (G : R3 → World)
    (A : Set World) : Prop where
  fit : Fit G box (closure A)
  side : EqOn G (OnePoint.some ∘ f) flank
  top : ∀ z ∈ slab, G (1,z) = ↑(d z)
  bottom : ∀ z ∈ slab, G (-1,z) = ↑(e z)

theorem Caps.block (p : Caps f d e) (q : Split (up (f '' flank) ∪ up (lids d e)) A P) :
    ∃ G, Block f d e G A := by
  obtain ⟨g,r,b,i,l⟩ := p
  obtain ⟨E,a⟩ := r.ball
  have c (x) (m : x ∈ cube) : E.symm ↑x = ↑(g x) := E.symm_apply_eq.mpr (a _ m).symm
  have w : E.symm '' equator = up (f '' flank) ∪ up (lids d e) := by
    rw [up,up,← image_union,← r.eq,Banks.equator,rimAt,image_image,image_image]
    exact image_congr c
  obtain ⟨H,t,y⟩ := choose_inside E.symm (show Split (E.symm '' equator) A P by rwa [w])
  let G := H ∘ (OnePoint.some : R3 → World)
  have h : G '' box = closure A := by
    rw [← y,← H.image_closure,compact_ball _ zero_lt_one]
    exact image_comp _ _ _
  have v : Fit G box (closure A) := h ▸ Fit.inclusion
    (H.continuous.comp OnePoint.continuous_coe).continuousOn
    (H.injective.comp OnePoint.coe_injective).injOn
  have u (x) (m : x ∈ cube) : G x = ↑(g x) :=
    (t (mem_image_of_mem _ m)).trans (c x m)
  exact ⟨G,v,fun x m => (u x (flank_cube m)).trans (congrArg OnePoint.some (b m)),
    fun z m => (u _ (top_mem m)).trans (congrArg OnePoint.some (i _ m)),
    fun z m => (u _ (bottom_mem m)).trans (congrArg OnePoint.some (l _ m))⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.SlopeTorus -/
section

/-! # The complementary solid torus with the prescribed meridian-longitude exchange -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F G : Domain → R3} {x y : R3} {u v z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
variable {f g : R3 → R3}
variable {A B P Q : Set World}

theorem glue_blocks {H J : R3 → World} (p : Block (firstBand F m) d e H A)
    (q : Block (secondBand F m) d e J B) (t : closure A ∩ closure B = up (lids d e)) :
    ∃ G, Fit G Tube (closure A ∪ closure B) ∧ EqOn G (OnePoint.some ∘ exchange F m) skin := by
  have k := isCompact_closedBall (0:R3) 1
  let f := H ∘ invFunOn east box
  let g := J ∘ invFunOn west box
  have a : Fit f (east '' box) (closure A) := p.fit.comp (east_fit.inverse k)
  have b : Fit g (west '' box) (closure B) := q.fit.comp (west_fit.inverse k)
  have ef (x) (n : x ∈ box) : f (east x) = H x := congrArg H (east_fit.left n)
  have eg (x) (n : x ∈ box) : g (west x) = J x := congrArg J (west_fit.left n)
  have h : EqOn f g ((east '' box) ∩ (west '' box)) := by
    rintro _ ⟨⟨x,i,rfl⟩,y,l,s⟩
    obtain ⟨rfl,v⟩ := ends_only i l s.symm
    rw [ef x i,← s,eg x i]
    obtain ⟨z,r,rfl|rfl⟩ := box_ends i v
    · rw [p.top _ r,q.top _ r]
    rw [p.bottom _ r,q.bottom _ r]
  have j : closure A ∩ closure B ⊆ f '' ((east '' box) ∩ (west '' box)) := by
    rw [t]
    have end_pt {x : R3} (u : x ∈ cube) (l : |x.1| = 1) :
        east x ∈ (east '' box) ∩ (west '' box) :=
      ⟨mem_image_of_mem _ (cube_box u),⟨x,cube_box u,(shared l x.2).symm⟩⟩
    rintro _ ⟨_,(⟨z,w,rfl⟩|⟨z,w,rfl⟩),rfl⟩
    · exact ⟨_,end_pt (top_mem w) abs_one,(ef _ (cube_box (top_mem w))).trans (p.top _ w)⟩
    exact ⟨_,end_pt (bottom_mem w) (by norm_num),(ef _ (cube_box (bottom_mem w))).trans (p.bottom _ w)⟩
  obtain ⟨G,w,u,v⟩ := a.glue b (k.image east_cont).isClosed (k.image west_cont).isClosed h j
  rw [← tube_eq] at w
  refine ⟨G,w,?_⟩
  rw [sides]
  rintro _ (⟨x,i,rfl⟩|⟨x,i,rfl⟩)
  · exact (u (mem_image_of_mem _ i.1)).trans ((ef x i.1).trans (p.side i))
  exact (v (mem_image_of_mem _ i.1)).trans ((eg x i.1).trans (q.side i))

theorem Parallel.exterior (j : Parallel F m d e) :
    ∃ G, Fit G Tube (inside F)ᶜ ∧ EqOn G (OnePoint.some ∘ exchange F m) skin := by
  obtain ⟨A,B,P,Q,c⟩ := j.cut
  obtain ⟨H,p⟩ := j.first_caps.block c.left
  obtain ⟨J,q⟩ := j.second_caps.block c.right
  obtain ⟨G,w,u⟩ := glue_blocks p q c.meet
  rw [c.cover,c.old.opposite] at w
  exact ⟨G,w,u⟩

theorem Lining.exterior (t : Lining F) (D : SlopeSquare F m) :
    ∃ G, Fit G Tube (inside F)ᶜ ∧ ∀ s u, G (s,rim u) = ↑(F (u,rim (s + m • u))) := by
  obtain ⟨e,j,q⟩ := (slope_disk D).parallel t
  obtain ⟨G,w,h⟩ := (Parallel.mk t (slope_disk D) j q).exterior
  exact ⟨G,w,fun s u => (h (show (s,rim u) ∈ skin from rim_norm _)).trans
    (congrArg OnePoint.some (exchange_rim _ _ _ _))⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.FitFactors -/
section

/-! # Two continuous parametrizations with identical fibers -/
namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {B : Set Z} {S : Set X} {T : Set Y} {f : Z → X} {g : Z → Y}

theorem Fit.factors [T2Space X] [Nonempty X] [Nonempty Y]
    (k : IsCompact B) (c : ContinuousOn f B) (d : ContinuousOn g B)
    (s : f '' B = S) (t : g '' B = T)
    (v : ∀ x ∈ B, ∀ y ∈ B, f x = f y ↔ g x = g y) :
    ∃ h, Fit h S T ∧ ∀ x ∈ B, h (f x) = g x := by
  let p (x) := (f x,g x)
  let D := p '' B
  have m : IsCompact D := k.image_of_continuousOn (c.prodMk d)
  have a : Fit Prod.fst D S := by
    refine ⟨continuous_fst.continuousOn,?_,?_,?_⟩
    · rintro _ ⟨x,i,rfl⟩; exact s.subset (mem_image_of_mem _ i)
    · rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ e
      exact Prod.ext e ((v _ i _ j).mp e)
    intro x i
    obtain ⟨z,b,rfl⟩ := s.symm.subset i
    exact ⟨_,mem_image_of_mem _ b,rfl⟩
  have b : Fit Prod.snd D T := by
    refine ⟨continuous_snd.continuousOn,?_,?_,?_⟩
    · rintro _ ⟨x,i,rfl⟩; exact t.subset (mem_image_of_mem _ i)
    · rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ e
      exact Prod.ext ((v _ i _ j).mpr e) e
    intro y i
    obtain ⟨z,j,rfl⟩ := t.symm.subset i
    exact ⟨_,mem_image_of_mem _ j,rfl⟩
  exact ⟨_,b.comp (a.inverse m),fun x i => congrArg (@Prod.snd X Y) (a.left (mem_image_of_mem _ i))⟩

end
end Tame
end

/-! ## Intrexagon.Between -/
section

/-! # A region between two surfaces with the common part fixed
The parametrization is a product except that the intervals over the
intersection of the surfaces collapse to single points. -/
namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T D P : Set X} {U V W : Set Y} {B : Set Z} {x y : X} {s t : ℝ}
    {f : X × ℝ → X} {g : Y × ℝ → Y} {h : X → Y}

abbrev times := Icc (0:ℝ) 1
theorem start_time : (0:ℝ) ∈ times := left_mem_Icc.mpr zero_le_one
theorem end_time : (1:ℝ) ∈ times := right_mem_Icc.mpr zero_le_one

structure Between (S T D : Set X) (f : X × ℝ → X) : Prop where
  cont : ContinuousOn f (S ×ˢ times)
  start : ∀ x ∈ S, f (x,0) = x
  finish : (fun x => f (x,1)) '' S = T
  all : f '' (S ×ˢ times) = D
  fibers : ∀ x ∈ S, ∀ y ∈ S, ∀ s ∈ times, ∀ t ∈ times,
    f (x,s) = f (y,t) ↔ x = y ∧ (s = t ∨ x ∈ T)

namespace Between
variable (p : Between S T D f)
include p

theorem left : S ⊆ D :=
  fun x m => p.all.subset ⟨(x,0),⟨m,start_time⟩,p.start _ m⟩
theorem right : T ⊆ D := by
  rw [← p.finish]
  rintro _ ⟨x,m,rfl⟩
  exact p.all.subset (mem_image_of_mem _ (show (x,(1:ℝ)) ∈ S ×ˢ times from ⟨m,end_time⟩))
theorem maps : MapsTo f (S ×ˢ times) D := image_subset_iff.mp p.all.subset

theorem fixed (m : x ∈ S) (n : x ∈ T) (i : t ∈ times) : f (x,t) = x :=
  ((p.fibers x m x m _ i _ start_time).mpr ⟨rfl,Or.inr n⟩).trans (p.start _ m)

theorem extend [T2Space X] [Nonempty X] [Nonempty Y] (k : IsCompact S)
    (q : Between U V W g) (a : Fit h S U) (e : ∀ x ∈ S, x ∈ T ↔ h x ∈ V) :
    ∃ H, Fit H D W ∧ EqOn H h S ∧ Fit H T V ∧
      ∀ x ∈ S, ∀ t ∈ times, H (f (x,t)) = g (h x,t) := by
  let b (u : X × ℝ) := (h u.1,u.2)
  have c : ContinuousOn b (S ×ˢ times) :=
    (a.cont.comp (continuous_fst.continuousOn (s:=S ×ˢ times)) (fun _ i => i.1)).prodMk continuous_snd.continuousOn
  have m : MapsTo b (S ×ˢ times) (U ×ˢ times) := fun _ i => ⟨a.maps i.1,i.2⟩
  have r : b '' (S ×ˢ times) = U ×ˢ times := by
    refine Subset.antisymm (image_subset_iff.mpr m) ?_
    rintro ⟨y,t⟩ ⟨i,j⟩
    obtain ⟨x,u,rfl⟩ := a.onto i
    exact ⟨(x,t),⟨u,j⟩,rfl⟩
  have u : (g ∘ b) '' (S ×ˢ times) = W := by rw [image_comp,r,q.all]
  have w : ∀ x ∈ S ×ˢ times, ∀ y ∈ S ×ˢ times, f x = f y ↔ (g ∘ b) x = (g ∘ b) y := by
    rintro ⟨x,s⟩ ⟨i,j⟩ ⟨y,t⟩ ⟨l,n⟩
    change f (x,s) = f (y,t) ↔ g (h x,s) = g (h y,t)
    rw [p.fibers _ i _ l _ j _ n,q.fibers _ (a.maps i) _ (a.maps l) _ j _ n,e _ i,a.inj.eq_iff i l]
  obtain ⟨H,j,s⟩ := Fit.factors (k.prod isCompact_Icc) p.cont (q.cont.comp c m) p.all u w
  have z (x) (i : x ∈ S) (t) (b : t ∈ times) : H (f (x,t)) = g (h x,t) := s (x,t) ⟨i,b⟩
  refine ⟨H,j,?_,?_,z⟩
  · intro x i
    simpa only [p.start _ i,q.start _ (a.maps i)] using z x i 0 start_time
  have t : H '' T = V := by
    rw [← p.finish,← image_comp]
    have r : EqOn (H ∘ fun x => f (x,1)) ((fun y => g (y,1)) ∘ h) S := fun x i => z x i 1 end_time
    rw [r.image_eq,image_comp,a.image,q.finish]
  exact t ▸ j.restrict p.right

end Between
end
end Tame
end

/-! ## Intrexagon.BetweenAdd -/
section

/-! # Adjoining the two common closed caps -/
namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T D P : Set X} {U V W : Set Y} {B : Set Z} {x y : X} {s t : ℝ}
    {f : X × ℝ → X} {g : Y × ℝ → Y} {h : X → Y}

theorem Between.add (p : Between S T D f) (c : IsClosed S) (k : IsClosed P)
    (j : D ∩ P ⊆ S ∩ T) : ∃ g, Between (S ∪ P) (T ∪ P) (D ∪ P) g := by
  classical
  let g (x : X × ℝ) := if x.1 ∈ P then x.1 else f x
  have r (x) (i : x ∈ P) (t) : g (x,t) = x := ite_eq_left i
  have l (x) (i : x ∈ S) (t) (m : t ∈ times) : g (x,t) = f (x,t) := by
    by_cases n : x ∈ P
    · exact (r x n t).trans (p.fixed i (j ⟨p.left i,n⟩).2 m).symm
    exact ite_eq_right n
  have a : EqOn g f (S ×ˢ times) := fun x i => l x.1 i.1 _ i.2
  have b : EqOn g Prod.fst (P ×ˢ times) := fun x i => r x.1 i.1 _
  have u (x) (i : x ∈ S) (s) (m : s ∈ times) (n : g (x,s) ∈ P) : g (x,s) = x := by
    have v := l x i s m
    have q := (j ⟨show g (x,s) ∈ D from v.symm ▸ p.maps ⟨i,m⟩,n⟩).1
    exact ((p.fibers _ q x i 0 start_time _ m).mp ((p.start _ q).trans v)).1
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · rw [union_prod]
    exact (p.cont.congr a).union_of_isClosed (continuous_fst.continuousOn.congr b)
      (c.prod isClosed_Icc) (k.prod isClosed_Icc)
  · rintro x (i|i)
    · exact (l x i _ start_time).trans (p.start _ i)
    exact r x i _
  · have e : EqOn (fun x => g (x,1)) (fun x => f (x,1)) S := fun _ i => l _ i _ end_time
    have d : EqOn (fun x => g (x,1)) id P := fun _ i => r _ i _
    rw [image_union,e.image_eq,d.image_eq,image_id,p.finish]
  · rw [union_prod,image_union,a.image_eq,b.image_eq,p.all]
    exact congrArg (D ∪ ·) (Subset.antisymm (image_subset_iff.mpr fun _ i => i.1)
      (fun x i => ⟨(x,0),⟨i,start_time⟩,rfl⟩))
  intro x i y q s m t n
  constructor
  · intro e
    have l' : x = y := by
      rcases i with i|i <;> rcases q with q|q
      · rw [l x i s m,l y q t n] at e
        exact ((p.fibers _ i _ q s m t n).mp e).1
      · rw [r _ q] at e
        exact (u x i s m (e.symm ▸ q)).symm.trans e
      · rw [r _ i] at e
        exact e.trans (u y q t n (e ▸ i))
      rwa [r _ i,r _ q] at e
    subst y
    refine ⟨rfl,?_⟩
    by_cases z : x ∈ P
    · exact Or.inr (Or.inr z)
    have v := i.resolve_right z
    rw [l _ v _ m,l _ v _ n] at e
    exact (((p.fibers _ v _ v _ m _ n).mp e).2).imp_right Or.inl
  rintro ⟨rfl,w⟩
  by_cases z : x ∈ P
  · rw [r _ z,r _ z]
  have v := i.resolve_right z
  rw [l _ v _ m,l _ v _ n]
  exact (p.fibers _ v _ v _ m _ n).mpr ⟨rfl,w.imp_right (fun u => u.resolve_right z)⟩

end
end Tame
end

/-! ## Intrexagon.BetweenParam -/
section

/-! # Recognizing a region from compact coordinates and its fibers -/
namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T D P : Set X} {U V W : Set Y} {B : Set Z} {x y : X} {s t : ℝ}
    {f : X × ℝ → X} {g : Y × ℝ → Y} {h : X → Y}

theorem Between.param [T2Space X] [Nonempty Z] {p : Z × ℝ → X} {M : Z → Prop}
    (k : IsCompact B) (c : ContinuousOn p (B ×ˢ times))
    (a : (fun z => p (z,0)) '' B = S) (b : (fun z => p (z,1)) '' B = T)
    (d : p '' (B ×ˢ times) = D)
    (i : ∀ x ∈ B, ∀ y ∈ B, ∀ s ∈ times, ∀ t ∈ times,
      p (x,s) = p (y,t) ↔ x = y ∧ (s = t ∨ M x)) : ∃ f, Between S T D f := by
  let u z := p (z,0)
  have q : Fit u B S :=
    ⟨c.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,start_time⟩),
      image_subset_iff.mp a.subset,fun _ m _ n e =>
        ((i _ m _ n _ start_time _ start_time).mp e).1,a.symm.subset⟩
  let v := invFunOn u B
  let w (x : X × ℝ) := (v x.1,x.2)
  let g := p ∘ w
  have r := q.inverse k
  have l (z) (m : z ∈ B) (t) : g (u z,t) = p (z,t) := by
    simp only [g,w,comp_apply,show v (u z) = z from q.left m]
  have j (z) (m : z ∈ B) : u z ∈ T ↔ M z := by
    rw [← b]
    constructor
    · rintro ⟨y,n,e⟩
      exact ((i z m y n _ start_time _ end_time).mp e.symm).2.resolve_left zero_ne_one
    intro h
    exact ⟨z,m,(i z m z m _ end_time _ start_time).mpr ⟨rfl,Or.inr h⟩⟩
  have t : MapsTo w (S ×ˢ times) (B ×ˢ times) := fun _ m => ⟨r.maps m.1,m.2⟩
  refine ⟨g,c.comp
    ((r.cont.comp (continuous_fst.continuousOn (s:=S ×ˢ times)) (fun _ h => h.1)).prodMk
      continuous_snd.continuousOn) t,?_,?_,?_,?_⟩
  · intro x m
    exact q.right m
  · have h : EqOn ((fun x => g (x,1)) ∘ u) (fun z => p (z,1)) B := fun _ m => l _ m 1
    rw [← q.image,← image_comp,h.image_eq,b]
  · have e : w '' (S ×ˢ times) = B ×ˢ times := by
      refine Subset.antisymm (image_subset_iff.mpr t) ?_
      rintro ⟨z,s⟩ ⟨m,n⟩
      exact ⟨(u z,s),⟨q.maps m,n⟩,Prod.ext (q.left m) rfl⟩
    rw [show g = p ∘ w from rfl,image_comp,e,d]
  intro x m y n s h t a
  obtain ⟨z,o,rfl⟩ := q.onto m
  obtain ⟨y,b,rfl⟩ := q.onto n
  rw [l _ o,l _ b,i _ o _ b s h t a,q.inj.eq_iff o b,j z o]

end
end Tame
end

/-! ## Intrexagon.LayerSquare -/
section

/-! # A square foliated by intervals parallel to one diagonal -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {x y : R3} {u v z : Plane} {t : T} {a b r : ℝ}
variable {m : ℤ} {e : Plane → R3} {k l : ℝ}

abbrev spanI := Icc (-1:ℝ) 1
def leaf (k r : ℝ) : Plane :=
  (k + (1-2*r)*(1-|k|),k - (1-2*r)*(1-|k|))

theorem leaf_bounds (n : k ∈ spanI) (h : r ∈ times) : leaf k r ∈ slab := by
  have v : |1-2*r| ≤ 1 := abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have w : |(1-2*r)*(1-|k|)| ≤ 1-|k| := by
    have u := sub_nonneg.mpr (abs_le.mpr n)
    rw [abs_mul,abs_of_nonneg u]
    exact mul_le_of_le_one_left u v
  change ‖leaf k r‖ ≤ 1
  rw [leaf,diagonal_norm]
  exact (add_le_add le_rfl w).trans (add_sub_cancel ..).le

theorem leaf_eq : leaf k a = leaf l b ↔ k = l ∧ (a = b ∨ |k| = 1) := by
  constructor
  · intro e
    have x := (Prod.mk.inj e).1
    have p := congrArg (fun z => (z.1+z.2)/2) e
    simp only [leaf,diagonal_center] at p
    subst l
    refine ⟨rfl,or_iff_not_imp_right.mpr fun h => ?_⟩
    have n := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h)) (add_left_cancel x)
    exact mul_left_cancel₀ two_ne_zero (sub_right_inj.mp n)
  rintro ⟨rfl,rfl|h⟩
  · rfl
  simp [leaf,h]

theorem leaf_covers (h : z ∈ slab) : ∃ k ∈ spanI, ∃ r ∈ times, leaf k r = z := by
  obtain ⟨k,v,rfl⟩ := diagonal_coords z
  change ‖(k+v,k-v)‖ ≤ 1 at h
  rw [diagonal_norm] at h
  have m : |v| ≤ 1-|k| := le_sub_iff_add_le'.mpr h
  have n : k ∈ spanI := abs_le.mp (sub_nonneg.mp ((abs_nonneg v).trans m))
  have j : ∃ r ∈ times, (1-2*r)*(1-|k|) = v := by
    have c : Continuous (fun r : ℝ => (1-2*r)*(1-|k|)) := by fun_prop
    apply intermediate_value_Icc' zero_le_one c.continuousOn
    norm_num
    simpa using abs_le.mp m
  obtain ⟨r,i,l⟩ := j
  exact ⟨k,n,r,i,by rw [leaf,l]⟩

/-- A leaf joins the two boundary points with the same coordinate mean. -/
theorem leaf_ends (i : k ∈ spanI) :
    leaf k 0 = rim (modOne ((3+k)/4)) ∧ leaf k 1 = rim (modOne ((1-k)/4)) := by
  obtain ⟨a,b,c,d⟩ := square_times (abs_le.mpr i)
  rw [show rim (modOne ((3+k)/4)) = squareParam _ from square_apply b,
    show rim (modOne ((1-k)/4)) = squareParam _ from square_apply a,c,d]
  norm_num [leaf,sub_eq_add_neg,add_comm]

end
end Tame.Subdivision
end

/-! ## Intrexagon.LayerWall -/
section

/-! # The two ends of the interval family are the original wall parametrizations -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F G : Domain → R3} {x : R3}
  {u v z : Plane} {s t : T} {a b r : ℝ}
variable {m : ℤ} {J : Domain → Sphere} {k l : ℝ}

abbrev windowT := (univ : Set T) ×ˢ spanI
def sweepTube (p : (T × ℝ) × ℝ) : Domain := (p.1.1,leaf p.1.2 p.2)

structure Exterior (R J : Domain → Sphere) (m : ℤ) : Prop where
  fit : Fit J Tube (R '' OpenTube)ᶜ
  rule : ∀ s u, J (s,rim u) = R (u,rim (s + m • u))

theorem InSpace.exterior (q : InSpace R E F) (t : Lining F) (D : SlopeSquare F m) :
    ∃ J, Exterior R J m := by
  obtain ⟨G,g,w⟩ := t.exterior D
  have u : E '' (R '' OpenTube) = inside F := by
    rw [inside,up,← image_comp,← image_comp]
    exact EqOn.image_eq (fun _ m => q.agrees _ (open_tube m))
  have a : Fit E.symm (inside F)ᶜ (R '' OpenTube)ᶜ := by
    rw [← u,← E.image_compl]
    exact ⟨E.symm.continuous.continuousOn,(E.injective.bijOn_image).symm
      ⟨fun _ _ => E.apply_symm_apply _,fun _ _ => E.symm_apply_apply _⟩⟩
  refine ⟨E.symm ∘ G,a.comp g,fun s u => ?_⟩
  rw [comp_apply,w,E.symm_apply_eq]
  exact (q.agrees _ (rim_norm _).le).symm

theorem sweepTube_cont : Continuous sweepTube := by unfold sweepTube leaf; fun_prop

theorem sweepTube_maps : MapsTo sweepTube (windowT ×ˢ times) Tube :=
  fun _ i => leaf_bounds i.1.2 i.2

theorem sweepTube_image : sweepTube '' (windowT ×ˢ times) = Tube := by
  refine Subset.antisymm (image_subset_iff.mpr sweepTube_maps) ?_
  rintro ⟨s,z⟩ i
  obtain ⟨k,n,r,j,h⟩ := leaf_covers (show z ∈ slab from i)
  exact ⟨((s,k),r),⟨⟨mem_univ _,n⟩,j⟩,Prod.ext rfl h⟩

theorem Exterior.boundary (p : Exterior R J m) {a : ℝ → T} {H : R3 → Domain}
    (j : ∀ k ∈ spanI, leaf k r = rim (a k)) (h : ∀ k z, H (k,z) = (a k,z)) :
    (fun x => J (sweepTube (x,r))) '' windowT = (R ∘ H) '' flank := by
  apply Subset.antisymm
  · rintro _ ⟨⟨s,k⟩,⟨_,l⟩,rfl⟩
    refine ⟨(k,rim (s+m • a k)),⟨box_iff.mpr ⟨l,(rim_norm _).le⟩,rim_norm _⟩,?_⟩
    simp only [comp_apply,h,sweepTube,j _ l,p.rule]
  rintro _ ⟨⟨k,z⟩,⟨l,n⟩,rfl⟩
  obtain ⟨s,rfl⟩ := edge_iff.mpr (show ‖z‖ = 1 from n)
  have u : k ∈ spanI := (box_iff.mp l).1
  exact ⟨(s-m • a k,k),⟨mem_univ _,u⟩,by
    simp only [comp_apply,h,sweepTube,j _ u,p.rule,sub_add_cancel]⟩

theorem Exterior.between (p : Exterior R J m) :
    ∃ f, Between ((R ∘ west) '' flank) ((R ∘ east) '' flank) (R '' OpenTube)ᶜ f := by
  apply Between.param (p:=J ∘ sweepTube) (B:=windowT) (M:=fun z => |z.2| = 1)
    (isCompact_univ.prod isCompact_Icc)
    (p.fit.cont.comp sweepTube_cont.continuousOn sweepTube_maps)
    (p.boundary (a:=fun k => modOne ((3+k)/4)) (fun _ l => (leaf_ends l).1) (fun _ _ => rfl))
    (p.boundary (a:=fun k => modOne ((1-k)/4)) (fun _ l => (leaf_ends l).2) (fun _ _ => rfl))
    (by rw [image_comp,sweepTube_image,p.fit.image])
  rintro ⟨s,k⟩ l ⟨v,u⟩ j a i b n
  rw [comp_apply,comp_apply,p.fit.inj.eq_iff (sweepTube_maps ⟨l,i⟩) (sweepTube_maps ⟨j,n⟩)]
  simp only [sweepTube,Prod.mk.injEq,leaf_eq,and_assoc]

end
end Tame.Subdivision
end

/-! ## Intrexagon.LayerTrim -/
section

/-! # Identifying the layer in a trimmed ball -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly WeakSakuma.Radial
variable {m : ℤ} {s : ℝ} {R Z : Domain → Sphere} {x : Sphere}
abbrev caps (H : Space ≃ₜ R3) (d e : Plane → R3) := pane H d ∪ pane H e

theorem ends_sub : ends H d e ⊆ caps H d e :=
  union_subset_union (image_mono (face_sub _)) (image_mono (face_sub _))

namespace Trim
variable (q : Trim K H S I O L P a b d e M)
include q

theorem both : surface S ∩ surface (reduced H d e M) = caps H d e :=
  Subset.antisymm (fun _ i => q.rim.subset ⟨i.2,q.old.split.right.limit i.1⟩)
    (subset_inter q.on_surface (q.rim.symm.subset.trans inter_subset_left))

theorem inner_eq (p : Solid H R L O d e s) : R '' OpenTube = (L ∪ O) ∪ ends H d e := by
  rw [image_inner p.fit.inj,p.fit.image,q.wall p]
  apply Subset.antisymm
  · rintro y ⟨m,n⟩
    refine or_iff_not_imp_right.mpr fun w => ?_
    rcases m with t|t
    · exact Or.inl ((q.small.split.left.edge.subset t).resolve_right (fun i => n ⟨Or.inl i,w⟩))
    exact Or.inr ((q.old.split.right.edge.subset t).resolve_right (fun i => n ⟨Or.inr i,w⟩))
  rintro y ((i|i)|i)
  · exact ⟨Or.inl (subset_closure i),fun n => n.1.elim
      (disjoint_left.mp q.small.split.miss i) (disjoint_left.mp q.old.split.miss (q.sub i))⟩
  · exact ⟨Or.inr (subset_closure i),fun n => n.1.elim
      (disjoint_left.mp q.small.split.swap.miss (q.guard i)) (disjoint_left.mp q.old.split.swap.miss i)⟩
  exact ⟨Or.inl (q.meet.symm.subset (ends_sub i)).1,fun n => n.2 i⟩

theorem layer_eq (p : Solid H R L O d e s) :
    (R '' OpenTube)ᶜ ∪ caps H d e = closure I \ L := by
  rw [q.inner_eq p,q.old.split.opposite]
  apply Subset.antisymm
  · rintro x (n|i)
    · exact ⟨fun o => n (Or.inl (Or.inr o)),fun l => n (Or.inl (Or.inl l))⟩
    obtain ⟨m,t⟩ := q.both.symm.subset i
    exact ⟨disjoint_right.mp q.old.split.swap.miss m,disjoint_right.mp q.small.split.miss t⟩
  rintro x ⟨n,o⟩
  exact or_iff_not_imp_left.mpr fun r => ends_sub
    ((not_not.mp r).resolve_left (not_or.mpr ⟨o,n⟩))

theorem between (p : Solid H R L O d e s) (h : Exterior R Z m) :
    ∃ f, Between (surface S) (surface (reduced H d e M)) (closure I \ L) f := by
  obtain ⟨g,t⟩ := h.between
  have c := (flank_compact.image_of_continuousOn
    (p.parts.second.full.cont.mono (show flank ⊆ box from fun _ v => v.1))).isClosed
  rw [q.west_wall p,q.east_wall p] at t
  rw [q.west_wall p] at c
  have k := (pane_closed H q.cut.new.left).union (pane_closed H q.cut.new.right)
  have j : (R '' OpenTube)ᶜ ∩ caps H d e ⊆
      (surface S \ ends H d e) ∩ (surface (reduced H d e M) \ ends H d e) := by
    rw [q.inner_eq p]
    rintro x ⟨n,l⟩
    obtain ⟨a,b⟩ := q.both.symm.subset l
    exact ⟨⟨a,fun i => n (Or.inr i)⟩,b,fun i => n (Or.inr i)⟩
  have l := t.add c k j
  have a : ∀ {U : Set Sphere}, caps H d e ⊆ U → U \ ends H d e ∪ caps H d e = U := by
    intro U u
    exact Subset.antisymm (union_subset sdiff_subset u) fun _ i => or_iff_not_imp_right.mpr
      fun n => ⟨i,fun r => n (ends_sub r)⟩
  change IsClosed (caps H d e) at k
  rw [a q.on_surface,a (q.both.symm.subset.trans inter_subset_right),q.layer_eq p] at l
  exact l

end Trim

end
end Tame.Subdivision
end

/-! ## Intrexagon.LayerExtend -/
section

/-! # Extending a prescribed boundary matching over a trimmed layer -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S D : Set Space} {a b u t l r : ℝ}
  {I O L P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly WeakSakuma.Radial
variable {m : ℤ} {s : ℝ} {R Z : Domain → Sphere} {x : Sphere}

variable {E : Sphere ≃ₜ World} {F : Domain → R3}
  {Y : Type} [TopologicalSpace Y] [Nonempty Y]
  {U' V' W' : Set Y} {h : Sphere → Y} {g : Y × ℝ → Y}

namespace Trim
variable (q : Trim K H S I O L P a b d e M)
include q

theorem prescribed (p : Solid H R L O d e s) (r : InSpace R E F) (D : SlopeSquare F m)
    (b : Between U' V' W' g) (j : Fit h (surface S) U')
    (u : ∀ x ∈ surface S, x ∈ caps H d e ↔ h x ∈ V') :
    ∃ J, Fit J (closure I \ L) W' ∧ EqOn J h (surface S) ∧
      Fit J (surface (reduced H d e M)) V' := by
  obtain ⟨Z,ex⟩ := r.exterior (r.lining q p) D
  obtain ⟨f,t⟩ := q.between p ex
  obtain ⟨J,k,l,y,_⟩ := t.extend q.old.split.closed.isCompact b j (fun x i =>
    (show x ∈ surface (reduced H d e M) ↔ x ∈ caps H d e by
      rw [← q.both,mem_inter_iff,and_iff_right i]).trans (u _ i))
  exact ⟨J,k,l,y⟩

end Trim
end
end Tame.Subdivision
end

/-! ## Intrexagon.CellLimit -/
section

/-! # Uniform convergence of maps and inverses under a common tail estimate -/
namespace Tame.Cells
open Set Filter Topology Metric
noncomputable section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Control after stage n, with n free to depend on the desired accuracy. -/
def Control (F : ℕ → X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m ≥ n, ∀ x, dist (F n x) (F m x) < ε

omit [MetricSpace X] in
theorem Control.uniform [CompleteSpace Y] {F : ℕ → X → Y}
    (h : Control F) : ∃ f : X → Y, TendstoUniformly F f atTop := by
  have c : UniformCauchySeqOn F atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε e
    obtain ⟨N,t⟩ := eventually_atTop.mp (h ε e)
    refine ⟨N,fun m a n b x _ => ?_⟩
    rcases le_total m n with mn|nm
    · exact t m a n mn x
    rw [dist_comm]
    exact t n b m nm x
  choose f s using fun x => cauchySeq_tendsto_of_complete (c.cauchySeq (mem_univ x))
  exact ⟨f,tendstoUniformlyOn_univ.mp (c.tendstoUniformlyOn_of_tendsto fun x _ => s x)⟩

theorem uniform_pair [CompleteSpace X] [CompleteSpace Y] {H : ℕ → X ≃ₜ Y}
    (a : Control (fun n => H n)) (b : Control (fun n => (H n).symm)) :
    ∃ M : X ≃ₜ Y, TendstoUniformly (fun n => H n) M atTop ∧
      TendstoUniformly (fun n => (H n).symm) M.symm atTop := by
  obtain ⟨f,cf⟩ := a.uniform
  obtain ⟨g,cg⟩ := b.uniform
  have u := cf.continuous (Eventually.of_forall fun n => (H n).continuous).frequently
  have v := cg.continuous (Eventually.of_forall fun n => (H n).symm.continuous).frequently
  refine ⟨⟨⟨f,g,?_,?_⟩,u,v⟩,cf,cg⟩
  · intro x
    exact tendsto_nhds_unique (cg.tendsto_comp v.continuousAt (cf.tendsto_at x))
      (by simp)
  intro y
  exact tendsto_nhds_unique (cf.tendsto_comp u.continuousAt (cg.tendsto_at y))
    (by simp)

end
end Tame.Cells
end

/-! ## Intrexagon.CellMatch -/
section

/-! # A shrinking matching theorem for ambient maps
For every piece moved after stage n, both its old and new image must
lie in a common target cell. The two compact sets meet corresponding
cells at every stage. No compatible choice of parametrizations is needed. -/
namespace Tame.Cells
open Set Filter Topology Metric
noncomputable section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {U : Set X} {V : Set Y} {H : ℕ → X ≃ₜ Y} {B : ℕ → Set (Set X)}

def Follows (U : Set X) (V : Set Y) (h : X ≃ₜ Y) (A : Set (Set X)) : Prop :=
  (∀ x ∈ U, ∃ C ∈ A, x ∈ C ∧ (V ∩ h '' C).Nonempty) ∧
  (∀ y ∈ V, ∃ C ∈ A, y ∈ h '' C ∧ (U ∩ C).Nonempty)

def Tight (h : X ≃ₜ Y) (A : Set (Set X)) (ε : ℝ) : Prop :=
  ∀ C ∈ A, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε ∧ dist (h x) (h y) < ε

def Stays (h g : X ≃ₜ Y) (A : Set (Set X)) : Prop :=
  ∀ x, h x = g x ∨ ∃ C ∈ A, x ∈ C ∧ g x ∈ h '' C

structure Shrinking (U : Set X) (V : Set Y) (H : ℕ → X ≃ₜ Y) (B : ℕ → Set (Set X)) : Prop where
  tracks : ∀ n, Follows U V (H n) (B n)
  stable : ∀ n m, n ≤ m → Stays (H n) (H m) (B n)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Tight (H n) (B n) ε

theorem Shrinking.controls (s : Shrinking U V H B) :
    Control (fun n => H n) ∧ Control (fun n => (H n).symm) := by
  constructor
  · intro ε pos
    filter_upwards [s.small ε pos] with n t m e x
    rcases s.stable _ _ e x with a|⟨C,c,b,y,d,r⟩
    · rwa [a,dist_self]
    exact r ▸ (t C c x b y d).2
  intro ε pos
  filter_upwards [s.small ε pos] with n t m e y
  rcases s.stable _ _ e ((H m).symm y) with a|⟨C,c,b,x,d,r⟩
  · rw [Homeomorph.apply_symm_apply] at a
    rwa [← (H n).eq_symm_apply.mpr a,dist_self]
  rw [Homeomorph.apply_symm_apply] at r
  rw [← (H n).eq_symm_apply.mpr r]
  exact (t C c x d _ b).1

theorem Shrinking.matching [CompleteSpace X] [CompleteSpace Y] (s : Shrinking U V H B)
    (c : IsClosed U) (d : IsClosed V) :
    ∃ M : X ≃ₜ Y, M '' U = V ∧ TendstoUniformly (fun n => H n) M atTop ∧
      TendstoUniformly (fun n => (H n).symm) M.symm atTop := by
  obtain ⟨M,a,b⟩ := uniform_pair (H:=H) s.controls.1 s.controls.2
  refine ⟨M,Subset.antisymm ?_ ?_,a,b⟩
  · rintro _ ⟨x,u,rfl⟩
    rw [← d.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε p
    obtain ⟨n,t,q⟩ := ((s.small _ (half_pos p)).and
      (Metric.tendstoUniformly_iff.mp a _ (half_pos p))).exists
    obtain ⟨C,m,i,_,v,z,k,rfl⟩ := (s.tracks n).1 x u
    exact ⟨_,v,lt_of_le_of_lt (dist_triangle _ _ _) (add_halves ε ▸
      (add_lt_add (q x) (t C m x i z k).2))⟩
  intro y v
  refine ⟨M.symm y,?_,M.apply_symm_apply _⟩
  rw [← c.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε p
  obtain ⟨n,t,q⟩ := ((s.small _ (half_pos p)).and
    (Metric.tendstoUniformly_iff.mp b _ (half_pos p))).exists
  obtain ⟨C,m,⟨x,i,rfl⟩,z,u,k⟩ := (s.tracks n).2 y v
  have h := q (H n x)
  rw [Homeomorph.symm_apply_apply] at h
  exact ⟨z,u,lt_of_le_of_lt (dist_triangle _ x _) (by
    simpa only [add_halves] using add_lt_add h (t C m x i z k).1)⟩

end
end Tame.Cells
end

/-! ## PairSpace -/
section

/-! Ambient motion of a pair of graphs in parallel planes. -/
namespace Tame.PairArc
open Set
noncomputable section

abbrev E := ℝ × ℂ

def Motion (S T : Set E) : Prop :=
  ∃ H : Time → E ≃ₜ E,
    Continuous (fun z : Time × E => H z.1 z.2) ∧
    Continuous (fun z : Time × E => (H z.1).symm z.2) ∧
    (∀ x, H 0 x = x) ∧ H 1 '' S = T

def curve (f g : ℝ → ℂ) :=
  {z : E | z.1 ∈ Icc (-1:ℝ) 1 ∧ (z.2 = f z.1 ∨ z.2 = g z.1)}

/-- Package a continuous deformation and its explicit inverse once for
the shear, the rotation, and the change of scale. -/
theorem Motion.of_inverse {S T : Set E} (F G : Time → E → E)
    (cf : Continuous fun z : Time × E => F z.1 z.2)
    (cg : Continuous fun z : Time × E => G z.1 z.2)
    (left : ∀ t x, G t (F t x) = x) (right : ∀ t x, F t (G t x) = x)
    (start : ∀ x, F 0 x = x) (finish : F 1 '' S = T) : Motion S T :=
  ⟨fun t => {
      toFun := F t
      invFun := G t
      left_inv := left t
      right_inv := right t
      continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) },
    cf,cg,start,finish⟩

/-- It suffices to check the endpoints on the two individual graphs. -/
theorem image_curve {f g u v : ℝ → ℂ} {H : E → E}
    (first : ∀ t, H (t,f t) = (t,u t)) (second : ∀ t, H (t,g t) = (t,v t)) :
    H '' curve f g = curve u v := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    change z = f t ∨ z = g t at hz
    rcases hz with rfl|rfl
    · exact (first t).symm ▸ (show (t,u t) ∈ curve u v from ⟨ht,.inl rfl⟩)
    exact (second t).symm ▸ (show (t,v t) ∈ curve u v from ⟨ht,.inr rfl⟩)
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change z = u t ∨ z = v t at hz
  rcases hz with rfl|rfl
  · exact ⟨(t,f t),⟨ht,.inl rfl⟩,first t⟩
  exact ⟨(t,g t),⟨ht,.inr rfl⟩,second t⟩

theorem Motion.trans {S T U : Set E} (h : Motion S T) (k : Motion T U) : Motion S U := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  obtain ⟨G,hg,hj,g₀,g₁⟩ := k
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf),
    hi.comp (continuous_fst.prodMk hj), ?_, ?_⟩
  · intro x
    exact (congrArg _ (h₀ x)).trans (g₀ x)
  change ((G 1) ∘ (F 1)) '' S = U
  rw [image_comp,h₁,g₁]

end
end Tame.PairArc
end

/-! ## PairShear -/
section

/-! # Centering two points at each height by subtracting their midpoint -/
namespace Tame.PairArc
open Set Topology
noncomputable section

theorem center (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g) :
    Motion (curve f g) (curve (fun t => (f t - g t)/2) (fun t => -((f t - g t)/2))) := by
  let b (x : ℝ) := (f x + g x)/2
  have cb : Continuous b := by unfold b; fun_prop
  let F (t : Time) (z : E) : E := (z.1,z.2-t.val • b z.1)
  let G (t : Time) (z : E) : E := (z.1,z.2+t.val • b z.1)
  have cF : Continuous (fun z : Time × E => F z.1 z.2) := by unfold F; fun_prop
  have cG : Continuous (fun z : Time × E => G z.1 z.2) := by unfold G; fun_prop
  refine Motion.of_inverse F G cF cG (by intros; simp [G,F]) (by intros; simp [F,G])
    (by intro x; simp [F]) ?_
  apply image_curve <;> intro t <;> simp [F,b] <;> ring

end
end Tame.PairArc
end

/-! ## PairGraph -/
section

/-!
# Reading a projected loop as a pair of arcs

The triangular wave has one minimum at the period seam and one maximum
halfway around the loop. Only the change of height has to
descend to the projection. Apply the translation used for the torus diagram.
-/
namespace Tame.PairArc
open Set Topology Function
noncomputable section

def wave (t : ℝ) := min (4*t-1) (3-4*t)

theorem shear_graph (u : ℝ → E) (cu : Continuous u) (per : Periodic u 1)
    (inj : Set.InjOn (Prod.snd ∘ u) (Ico 0 1)) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      f (-1) = g (-1) ∧ f 1 = g 1 ∧ (∀ x ∈ Ioo (-1:ℝ) 1, f x ≠ g x) ∧
      Motion (range u) (curve f g) := by
  let a := fun t : ℝ => (t+1)/4
  let b := fun t : ℝ => 1 - (t+1)/4
  let f := fun t => (u (a t)).2
  let g := fun t => (u (b t)).2
  have cut (t : ℝ) : u (Int.fract t) = u t := by
    simpa only [Int.fract,mul_one] using per.sub_int_mul_eq (x := t) ⌊t⌋
  have rng : range u = u '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    exact ⟨Int.fract t,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,cut t⟩
  refine ⟨f,g,by unfold f a; fun_prop,by unfold g b; fun_prop,?_,?_,?_,?_⟩
  · simpa [f,g,a,b] using congrArg Prod.snd (per 0).symm
  · unfold f g a b
    norm_num
  · intro x hx e
    have lt := hx.1
    have gt := hx.2
    have k : a x = b x := inj ⟨by unfold a; linarith,by unfold a; linarith⟩
      ⟨by unfold b; linarith,by unfold b; linarith⟩ e
    unfold a b at k
    linarith
  let v (t : Time) := u t.val
  let h : C(Time,ℝ) := ⟨fun x => wave x.val,by unfold wave; fun_prop⟩
  have repr (x : Time) : ∃ t ∈ Ico (0:ℝ) 1, v x = u t ∧ h x = wave t := by
    rcases x.property.2.eq_or_lt with e|lt
    · exact ⟨0,⟨le_rfl,zero_lt_one⟩,by simp [v,e,show u 1 = u 0 by simpa using per 0],
        by change wave x.val = wave 0; rw [e]; norm_num [wave]⟩
    exact ⟨x.val,⟨x.property.1,lt⟩,rfl,rfl⟩
  have same (x y : Time) (e : (v x).2 = (v y).2) :
      h x - (v x).1 = h y - (v y).1 := by
    obtain ⟨s,hs,es,bs⟩ := repr x
    obtain ⟨t,ht,et,bt⟩ := repr y
    rw [es,et] at e
    rw [es,et,bs,bt,show s = t from inj hs ht e]
  obtain ⟨H,c,d,i,he⟩ := Diagram.translate_height (u := v) (cu.comp continuous_subtype_val) h same
  have val (t) (ht : t ∈ Icc (0:ℝ) 1) : H 1 (u t) = (wave t,(u t).2) := he ⟨t,ht⟩
  refine ⟨H,c,d,i,?_⟩
  rw [rng,image_image]
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    simp only [val t ht]
    change wave t ∈ Icc (-1:ℝ) 1 ∧ ((u t).2 = f (wave t) ∨ (u t).2 = g (wave t))
    rw [wave]
    obtain ⟨lo,hi⟩ := ht
    rcases le_total (4*t-1) (3-4*t) with h1|h2
    · rw [min_eq_left h1]
      refine ⟨⟨by linarith,by linarith⟩,Or.inl ?_⟩
      unfold f a
      rw [show (4*t-1+1)/4 = t by ring]
    rw [min_eq_right h2]
    refine ⟨⟨by linarith,by linarith⟩,Or.inr ?_⟩
    unfold g b
    rw [show 1-(3-4*t+1)/4 = t by ring]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ Icc (-1:ℝ) 1 at hx
  obtain ⟨lo,hi⟩ := hx
  change y = f x ∨ y = g x at hy
  rcases hy with rfl|rfl
  · have mem : a x ∈ Icc (0:ℝ) 1 := by unfold a; constructor <;> linarith
    refine ⟨a x,mem,?_⟩
    simp only [val _ mem,wave]
    rw [min_eq_left (by unfold a; linarith),show 4*a x - 1 = x by unfold a; ring]
  have mem : b x ∈ Icc (0:ℝ) 1 := by unfold b; constructor <;> linarith
  refine ⟨b x,mem,?_⟩
  simp only [val _ mem,wave]
  rw [min_eq_right (by unfold b; linarith),show 3-4*b x = x by unfold b; ring]

end
end Tame.PairArc
end

/-! ## PairLift -/
section

/-! Extend both sheets by their common endpoints outside the active heights. -/
namespace Tame.PairArc
open Set Function

theorem lift_graph (u : ℝ → E) (cu : Continuous u) (per : Periodic u 1)
    (inj : Set.InjOn (Prod.snd ∘ u) (Ico 0 1)) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      (∀ t, f t ≠ g t ↔ t ∈ Ioo (-1:ℝ) 1) ∧ Motion (range u) (curve f g) := by
  obtain ⟨f,g,cf,cg,neg,pos,ne,m⟩ := shear_graph u cu per inj
  let p (t : ℝ) := max (-1:ℝ) (min t 1)
  have cp : Continuous p := by unfold p; fun_prop
  have pe (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : p t = t := by
    unfold p
    rw [min_eq_left ht.2,max_eq_right ht.1]
  refine ⟨f ∘ p,g ∘ p,cf.comp cp,cg.comp cp,?_,?_⟩
  · intro t
    simp only [comp_apply]
    constructor
    · intro h
      constructor
      · by_contra! bad
        exact h (by rw [show p t = -1 from max_eq_left ((min_le_left _ _).trans bad),neg])
      · by_contra! bad
        exact h (by rw [show p t = 1 by unfold p; rw [min_eq_right bad,max_eq_right (by norm_num : (-1:ℝ) ≤ 1)],pos])
    intro ht
    rw [pe _ (Ioo_subset_Icc_self ht)]
    exact ne _ ht
  suffices curve (f ∘ p) (g ∘ p) = curve f g by rwa [this]
  ext z
  change (_ ∧ (z.2 = f (p z.1) ∨ z.2 = g (p z.1))) ↔ _
  constructor
  · rintro ⟨hz,h⟩
    rw [pe _ hz] at h
    exact ⟨hz,h⟩
  rintro ⟨hz,h⟩
  exact ⟨hz,by rw [pe _ hz]; exact h⟩

end Tame.PairArc
end

/-! ## PairPhase -/
section

/-!
# A continuous rotation angle on the open interval

Contract the interval to zero and lift the resulting homotopy through
the covering map from real angles to the unit circle. The two endpoints
are deliberately excluded from the continuity assertion. The direction
can wind infinitely often as either endpoint approaches.
-/
namespace Tame.PairArc
open Set
noncomputable section

private theorem open_angle (g : Ioo (-1:ℝ) 1 → Circle) (cg : Continuous g) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioo (-1:ℝ) 1) ∧
      ∀ x : Ioo (-1:ℝ) 1, Circle.exp (r x) = g x := by
  let S := Ioo (-1:ℝ) 1
  have : ContractibleSpace S :=
    (convex_Ioo (-1:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  obtain ⟨a,c,e⟩ := WeakSakuma.Tower.contractible_lift Circle.isCoveringMap_exp
    Circle.exp_surjective g cg
  let r (t : ℝ) := if ht : t ∈ S then a ⟨t,ht⟩ else 0
  have h (t : S) : r t = a t := dif_pos t.property
  refine ⟨r,continuousOn_iff_continuous_restrict.mpr ?_,fun t => (congrArg Circle.exp (h t)).trans (e t)⟩
  rwa [show S.domRestrict r = a from funext h]

theorem phase (f : ℝ → ℂ) (cf : Continuous f) (nz : ∀ t, f t ≠ 0 ↔ t ∈ Ioo (-1:ℝ) 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (-1:ℝ) 1) ∧
      ∀ t, Complex.exp ((θ t : ℂ)*Complex.I) * f t = (‖f t‖ : ℂ) := by
  let S := Ioo (-1:ℝ) 1
  let v (t : S) : ℂ := (‖f t‖ : ℂ) / f t
  have nv (t : S) : f t ≠ 0 := (nz t).mpr t.property
  have mag (t : S) : ‖v t‖ = 1 := by
    rw [show v t = _ / f t from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (nv t))]
  let g (t : S) : Circle := ⟨v t,mem_sphere_zero_iff_norm.mpr (mag t)⟩
  have cv : Continuous v :=
    (Complex.continuous_ofReal.comp (cf.comp continuous_subtype_val).norm).div
      (cf.comp continuous_subtype_val) nv
  have cg : Continuous g := cv.subtype_mk _
  obtain ⟨θ,cθ,eq⟩ := open_angle g cg
  refine ⟨θ,cθ,fun t => ?_⟩
  by_cases ht : t ∈ S
  · have e := congrArg (fun z : Circle => (z : ℂ)) (eq ⟨t,ht⟩)
    change Complex.exp ((θ t : ℂ)*Complex.I) = (‖f t‖ : ℂ) / f t at e
    rw [e,div_mul_cancel₀ _ ((nz t).mpr ht)]
  have zero := not_ne_iff.mp (mt (nz t).mp ht)
  simp [zero]

end
end Tame.PairArc
end

/-! ## PairRotation -/
section

/-!
# Rotating a pair in each plane with shrinking support

The rotation has the requested phase at radius r. Outside radius 2r
it is the identity. Near the ends of the interval this bounds the
displacement by 4r even if the phase has no finite limit.
-/
namespace Tame.PairArc
open Set Filter Topology
noncomputable section

def band (r d : ℝ) := max 0 (2*r-d) / r

def turn (r θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((θ * band r ‖z‖ : ℝ) : ℂ) * Complex.I) * z

private theorem radius (r θ : ℝ) (z : ℂ) : ‖turn r θ z‖ = ‖z‖ := by
  rw [turn,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

private theorem undo (r θ : ℝ) (z : ℂ) : turn r (-θ) (turn r θ z) = z := by
  rw [turn,radius,turn,neg_mul,Complex.ofReal_neg,neg_mul,← mul_assoc,← Complex.exp_add]
  simp

private theorem motion_bound (r θ : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    ‖turn r θ z - z‖ ≤ 4*r := by
  rcases le_total ‖z‖ (2*r) with h|h
  · apply (norm_sub_le _ _).trans
    rw [radius]
    linarith
  have off : band r ‖z‖ = 0 := by
    rw [band,max_eq_left (sub_nonpos.mpr h),zero_div]
  simp [turn,off,hr]

private theorem joint (r : ℝ → ℝ) (cr : Continuous r) (nn : ∀ t, 0 ≤ r t)
    (θ : Time × E → ℝ) (ct : ∀ p : Time × E, r p.2.1 ≠ 0 → ContinuousAt θ p) :
    Continuous (fun p : Time × E => turn (r p.2.1) (θ p) p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have rr : ContinuousAt (fun y : Time × E => r y.2.1) p :=
    (cr.comp continuous_snd.fst).continuousAt
  have zz : ContinuousAt (fun y : Time × E => y.2.2) p := continuous_snd.snd.continuousAt
  by_cases hr : r p.2.1 = 0
  · have goal : Tendsto
        (fun y : Time × E => turn (r y.2.1) (θ y) y.2.2 - y.2.2) (𝓝 p) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have le (y : Time × E) := motion_bound (r y.2.1) (θ y) (nn y.2.1) y.2.2
      exact squeeze_zero (fun y : Time × E => norm_nonneg (turn (r y.2.1) (θ y) y.2.2 - y.2.2)) le (by
        simpa only [hr,mul_zero] using (tendsto_const_nhds (x := (4:ℝ))).mul rr.tendsto)
    have same : turn (r p.2.1) (θ p) p.2.2 = p.2.2 := by simp [hr,turn,band]
    rw [ContinuousAt,same]
    simpa using goal.add zz.tendsto
  have cb : ContinuousAt (fun y : Time × E => band (r y.2.1) ‖y.2.2‖) p :=
    (continuousAt_const.max ((continuousAt_const.mul rr).sub zz.norm)).div rr hr
  exact ((((ct p hr).mul cb).ofReal.mul continuousAt_const).cexp).mul zz

def swing (r θ : ℝ → ℝ) (s : Time) (p : E) : E :=
  (p.1,turn (r p.1) (s.val * θ p.1) p.2)

private theorem swing_cont (r θ : ℝ → ℝ) (cr : Continuous r) (nn : ∀ t, 0 ≤ r t)
    (ht : ∀ t, r t ≠ 0 → ContinuousAt θ t) :
    Continuous (fun p : Time × E => swing r θ p.1 p.2) := by
  refine continuous_snd.fst.prodMk (joint r cr nn (fun p => p.1.val * θ p.2.1) ?_)
  intro p hp
  exact continuous_fst.subtype_val.continuousAt.mul
    ((ht _ hp).comp (f := fun z : Time × E => z.2.1) (x := p) continuous_snd.fst.continuousAt)

private theorem swing_inverse (r θ : ℝ → ℝ) (s : Time) (p : E) :
    swing r (-θ) s (swing r θ s p) = p := by simp [swing,undo]

theorem rotate (f : ℝ → ℂ) (cf : Continuous f) (θ : ℝ → ℝ)
    (ct : ∀ t, f t ≠ 0 → ContinuousAt θ t)
    (acts : ∀ t, Complex.exp ((θ t : ℂ)*Complex.I) * f t = (‖f t‖ : ℂ)) :
    Motion (curve f (fun t => -f t)) (curve (fun t => (‖f t‖ : ℂ)) (fun t => -(‖f t‖ : ℂ))) := by
  let r := fun t => ‖f t‖
  have c := swing_cont r θ cf.norm (fun _ => norm_nonneg _)
    (fun t ht => ct t (norm_ne_zero_iff.mp ht))
  have inv := swing_cont r (-θ) cf.norm (fun _ => norm_nonneg _)
    (fun t ht => (ct t (norm_ne_zero_iff.mp ht)).neg)
  have step (t : ℝ) : turn (r t) (θ t) (f t) = (‖f t‖ : ℂ) := by
    by_cases h : f t = 0
    · simp [turn,h]
    have pos := norm_pos_iff.mpr h
    have b : band (r t) ‖f t‖ = 1 := by
      unfold band r
      rw [show 2*‖f t‖ - ‖f t‖ = ‖f t‖ by ring,max_eq_right pos.le,div_self pos.ne']
    rw [turn,b,mul_one,acts]
  refine Motion.of_inverse (swing r θ) (swing r (-θ)) c inv (swing_inverse r θ)
    (by simpa only [neg_neg] using! swing_inverse r (-θ)) ?_ ?_
  · intro p
    simp [swing,turn]
  have opposite (t) : turn (r t) (θ t) (-f t) = -turn (r t) (θ t) (f t) := by simp [turn]
  apply image_curve <;> intro t <;> simp [swing,opposite,step]

end
end Tame.PairArc
end

/-! ## PairScale -/
section

/-!
# Scaling a pair of opposite real points

Move just the real coordinate. On the interval between the two points
use linear interpolation. Outside the interval translate by the motion
of the nearest endpoint. At a collapsed pair, the displacement bound
gives continuity of the motion and the inverse simultaneously.
-/
namespace Tame.PairArc
open Set Filter
open scoped Topology
noncomputable section

def shift (a b x : ℝ) :=
  x + min 1 (max (-1) (x/a)) * (b-a)

private theorem shift_neg {a : ℝ} (b : ℝ) (ha : 0 < a) {x : ℝ} (hx : x ≤ -a) :
    shift a b x = x - (b-a) := by
  have e : x / a ≤ -1 := (div_le_iff₀ ha).mpr (by simpa using hx)
  unfold shift
  rw [max_eq_left e,min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  ring

private theorem shift_pos {a : ℝ} (b : ℝ) (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    shift a b x = x + (b-a) := by
  have e : 1 ≤ x / a := (one_le_div ha).mpr hx
  unfold shift
  rw [min_eq_left (e.trans (le_max_right _ _)),one_mul]

private theorem shift_mid {a : ℝ} (b : ℝ) (ha : 0 < a) {x : ℝ}
    (hl : -a ≤ x) (hr : x ≤ a) : shift a b x = (x/a)*b := by
  have e : -1 ≤ x / a := (le_div_iff₀ ha).mpr (by simpa using hl)
  unfold shift
  rw [max_eq_right e,min_eq_right ((div_le_one ha).mpr hr)]
  field_simp
  ring

private theorem shift_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a = 0 ↔ b = 0) (x : ℝ) : shift b a (shift a b x) = x := by
  rcases ha.eq_or_lt with hz|p
  · simp [shift,he.mp hz.symm,hz.symm]
  have q : 0 < b := hb.lt_of_ne fun e => p.ne' (he.mpr e.symm)
  by_cases l : x ≤ -a
  · rw [shift_neg b p l,shift_neg a q (by linarith)]
    ring
  by_cases r : a ≤ x
  · rw [shift_pos b p r,shift_pos a q (by linarith)]
    ring
  have lo : -1 ≤ x/a := (le_div_iff₀ p).mpr (by linarith)
  have hi : x/a ≤ 1 := (div_le_one p).mpr (by linarith)
  rw [shift_mid b p (by linarith) (by linarith),
    shift_mid a q (by simpa using mul_le_mul_of_nonneg_right lo q.le)
      (by simpa using mul_le_mul_of_nonneg_right hi q.le)]
  field_simp

private theorem shift_cont {X : Type*} [TopologicalSpace X] {a b x : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cx : Continuous x)
    (zero : ∀ p, a p = 0 → b p = 0) : Continuous fun p => shift (a p) (b p) (x p) := by
  unfold shift
  apply cx.add
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : a p = 0
  · rw [ContinuousAt]
    simp only [h,zero p h,sub_self,mul_zero]
    apply squeeze_zero_norm (a := fun t => |b t - a t|)
    · intro t
      rw [Real.norm_eq_abs,abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
    · have lim := (cb.sub ca).abs.tendsto p
      simpa only [Pi.sub_apply,h,zero p h,sub_self,abs_zero] using! lim
  exact (continuousAt_const.min (continuousAt_const.max
    (cx.continuousAt.div ca.continuousAt h))).mul (cb.sub ca).continuousAt

def adj (a b : ℝ) (z : ℂ) : ℂ := z + ↑(shift a b z.re - z.re)

private theorem adj_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {z : X → ℂ}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z)
    (zero : ∀ p, a p = 0 → b p = 0) : Continuous fun p => adj (a p) (b p) (z p) := by
  have cre := Complex.continuous_re.comp cz
  exact cz.add (Complex.continuous_ofReal.comp ((shift_cont ca cb cre zero).sub cre))

private theorem adj_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a = 0 ↔ b = 0) (z : ℂ) : adj b a (adj a b z) = z := by
  have h : ∀ u v : ℝ, ∀ w : ℂ, (adj u v w).re = shift u v w.re :=
    fun _ _ _ => by simp [adj]
  apply Complex.ext
  · rw [h,h,shift_inv ha hb he]
  simp [adj]

private theorem adj_real {a b : ℝ} (ha : 0 ≤ a) (he : a = 0 → b = 0) :
    adj a b ↑a = ↑b ∧ adj a b (-↑a) = -↑b := by
  rcases ha.eq_or_lt with e|p
  · simp [adj,shift,e.symm,he e.symm]
  unfold adj
  rw [Complex.ofReal_re,Complex.neg_re,Complex.ofReal_re,shift_pos b p le_rfl,shift_neg b p le_rfl]
  push_cast
  constructor <;> ring

theorem scale (r R : ℝ → ℝ) (cr : Continuous r) (cR : Continuous R)
    (pr : ∀ t, 0 ≤ r t) (pR : ∀ t, 0 ≤ R t) (zero : ∀ t, r t = 0 ↔ R t = 0) :
    Motion (curve (fun t => (r t : ℂ)) (fun t => -(r t : ℂ)))
      (curve (fun t => (R t : ℂ)) (fun t => -(R t : ℂ))) := by
  let b (s : Time) (t : ℝ) := (1-s.val) * r t + s.val * R t
  have cb : Continuous (fun z : Time × E => b z.1 z.2.1) := by unfold b; fun_prop
  have pb (s : Time) (t : ℝ) : 0 ≤ b s t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (pr t)) (mul_nonneg s.2.1 (pR t))
  have zb (s : Time) (t : ℝ) : r t = 0 ↔ b s t = 0 := by
    constructor
    · intro h
      simp [b,h,(zero t).mp h]
    · intro h
      by_contra e
      have p : 0 < r t := (pr t).lt_of_ne (Ne.symm e)
      have q : 0 < R t := (pR t).lt_of_ne (fun k => e ((zero t).mpr k.symm))
      apply (ne_of_gt (show 0 < b s t from ?_)) h
      rcases s.2.1.eq_or_lt with l|l
      · simpa [b,← l] using p
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) p.le) (mul_pos l q)
  let F (s : Time) (x : E) : E := (x.1,adj (r x.1) (b s x.1) x.2)
  let G (s : Time) (x : E) : E := (x.1,adj (b s x.1) (r x.1) x.2)
  have cf : Continuous fun z : Time × E => F z.1 z.2 :=
    continuous_snd.fst.prodMk (adj_cont (cr.comp continuous_snd.fst) cb continuous_snd.snd
      (fun z => (zb z.1 z.2.1).mp))
  have cg : Continuous fun z : Time × E => G z.1 z.2 :=
    continuous_snd.fst.prodMk (adj_cont cb (cr.comp continuous_snd.fst) continuous_snd.snd
      (fun z => (zb z.1 z.2.1).mpr))
  refine Motion.of_inverse F G cf cg
    (fun s x => Prod.ext rfl (adj_inv (pr x.1) (pb s x.1) (zb s x.1) x.2))
    (fun s x => Prod.ext rfl (adj_inv (pb s x.1) (pr x.1) (zb s x.1).symm x.2)) ?_ ?_
  · intro x
    simp [F,b,adj,shift]
  apply image_curve <;> intro t
  · simp only [F,show b 1 t = R t by simp [b],(adj_real (pr t) (zero t).mp).1]
  · simp only [F,show b 1 t = R t by simp [b],(adj_real (pr t) (zero t).mp).2]

end
end Tame.PairArc
end

/-! ## PairStraight -/
section

/-! Straightening two arcs with a common height coordinate by ambient motion. -/
namespace Tame.PairArc
open Set Filter Topology

theorem straighten (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g)
    (nz : ∀ t, f t ≠ g t ↔ t ∈ Ioo (-1:ℝ) 1) :
    Motion (curve f g)
      (curve (fun t => (Real.sqrt (1-t^2) : ℂ)) (fun t => -(Real.sqrt (1-t^2) : ℂ))) := by
  let h (t : ℝ) := (f t - g t)/2
  have ch : Continuous h := by unfold h; fun_prop
  have nh (t : ℝ) : h t ≠ 0 ↔ t ∈ Ioo (-1:ℝ) 1 := by
    simpa [h,sub_eq_zero] using nz t
  obtain ⟨θ,ct,act⟩ := phase h ch nh
  have tc (t) (ne : h t ≠ 0) : ContinuousAt θ t :=
    ct.continuousAt (isOpen_Ioo.mem_nhds ((nh t).mp ne))
  refine (center f g cf cg).trans ((rotate h ch θ tc act).trans ?_)
  refine scale (fun t => ‖h t‖) (fun t => Real.sqrt (1-t^2)) ch.norm
    (by fun_prop) (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) ?_
  intro t
  rw [norm_eq_zero,Real.sqrt_eq_zero']
  have u := nh t
  rw [← not_iff_not,not_le,sub_pos]
  exact u.trans ((sq_lt_one_iff_abs_lt_one t).trans abs_lt).symm

end Tame.PairArc
end

/-! ## PairCoordinates -/
section

/-! The round circle in coordinates with real height and complex fibers. -/
namespace Tame.PairArc
open Set
noncomputable section

def coordinates : Space ≃ₜ E where
  toFun x := (x 0, (⟨x 1,x 2⟩ : ℂ))
  invFun z := !₂[z.1,z.2.re,z.2.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := rfl
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    exact Complex.continuous_im.comp continuous_snd

theorem coordinates_circle :
    coordinates '' roundCircle =
      curve (fun t => (Real.sqrt (1-t^2) : ℂ)) (fun t => -(Real.sqrt (1-t^2) : ℂ)) := by
  rw [roundCircle,← range_comp]
  change range (fun t : ℝ => (Real.cos t, (Real.sin t : ℂ))) = _
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    refine ⟨⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩,?_⟩
    change (Real.sin t : ℂ) = (Real.sqrt (1-Real.cos t^2) : ℂ) ∨
      (Real.sin t : ℂ) = -(Real.sqrt (1-Real.cos t^2) : ℂ)
    rw [show 1-Real.cos t^2 = Real.sin t^2 by linarith [Real.cos_sq_add_sin_sq t],
      Real.sqrt_sq_eq_abs]
    rcases le_total 0 (Real.sin t) with pos|neg
    · exact Or.inl (by rw [abs_of_nonneg pos])
    exact Or.inr (by rw [abs_of_nonpos neg,Complex.ofReal_neg,neg_neg])
  rintro ⟨t,z⟩ ⟨⟨lo,hi⟩,hz⟩
  change -1 ≤ t at lo
  change t ≤ 1 at hi
  change z = (Real.sqrt (1-t^2) : ℂ) ∨ z = -(Real.sqrt (1-t^2) : ℂ) at hz
  rcases hz with rfl | rfl
  · exact ⟨Real.arccos t, Prod.ext (Real.cos_arccos lo hi) (congrArg Complex.ofReal (Real.sin_arccos t))⟩
  exact ⟨-Real.arccos t, by simp only [Real.cos_neg,Real.sin_neg,Real.cos_arccos lo hi,
    Real.sin_arccos,Complex.ofReal_neg]⟩

end
end Tame.PairArc
end

/-! ## PairLoop -/
section

/-!
# Injective projection of a continuous closed curve

A shear assigns a common height parameter to the two halves of the
curve. Centering, rotating, and rescaling the two points in each
intermediate slice gives an ambient isotopy to a round circle.
-/
namespace Tame.PairArc
open Set
noncomputable section

theorem Motion.pull {S T : Set Space} (h : Motion (coordinates '' S) (coordinates '' T)) :
    AmbientIsotopic S T := by
  obtain ⟨F,cf,ci,id0,im⟩ := h
  let G (s : Time) := (coordinates.trans (F s)).trans coordinates.symm
  refine ⟨G,coordinates.symm.continuous.comp
      (cf.comp (continuous_fst.prodMk (coordinates.continuous.comp continuous_snd))),
    coordinates.symm.continuous.comp
      (ci.comp (continuous_fst.prodMk (coordinates.continuous.comp continuous_snd))),?_,?_⟩
  · intro x
    change coordinates.symm (F 0 (coordinates x)) = x
    rw [id0,coordinates.symm_apply_apply]
  apply Set.image_injective.mpr coordinates.injective
  rw [← im,image_image,image_image]
  exact image_congr fun _ _ => coordinates.apply_symm_apply _

theorem projected_loop (u : ℝ → Space) (cu : Continuous u) (per : Function.Periodic u 1)
    (inj : InjOn (fun t => (⟨u t 1,u t 2⟩ : ℂ)) (Ico (0:ℝ) 1)) : IsUnknot (range u) := by
  have cyc : Function.Periodic (coordinates ∘ u) 1 := fun t => congrArg coordinates (per t)
  obtain ⟨f,g,cf,cg,nz,m⟩ := lift_graph (coordinates ∘ u) (coordinates.continuous.comp cu) cyc inj
  apply Motion.pull
  rw [coordinates_circle,← range_comp]
  exact m.trans (straighten f g cf cg nz)

end
end Tame.PairArc
end

/-! ## RoundTriangle -/
section

/-! # The round circle is ambiently isotopic to an embedded triangle

This provides the reverse implication in the exact reduction to images
of a circle. No polygonal chart is part of that residual statement.
-/
namespace Tame
open Set
noncomputable section

def triangle : Fin 3 → Space := ![!₂[0,0,0], !₂[0,1,0], !₂[0,0,1]]

private theorem triangle_embedding : Function.Injective (polygonMap triangle) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  have a := congrArg (fun v : Space => v 1) e
  have b := congrArg (fun v : Space => v 2) e
  obtain ⟨s,hs⟩ := s
  obtain ⟨t,ht⟩ := t
  simp only [mem_Ico] at hs ht
  fin_cases i <;> fin_cases j <;>
    norm_num [polygonMap,edge,triangle,Fin.reduceFinMk,Fin.reduceAdd] at a b
  all_goals
    first
    | exact Prod.ext rfl (Subtype.ext (by linarith only [a,b]))
    | exfalso
      linarith only [hs.1,hs.2,ht.1,ht.2,a,b]

private theorem triangle_unknot : IsUnknot (range (polygonMap triangle)) := by
  obtain ⟨K,e,_⟩ := polygon_knot (n := 0) triangle triangle_embedding
  have zero : ∀ t, K.curve t 0 = 0 := by
    intro t
    obtain ⟨⟨i,s⟩,h⟩ := (show K.curve t ∈ range (polygonMap triangle) by rw [← e]; exact mem_range_self t)
    rw [← h]
    have flat : ∀ j, triangle j 0 = 0 := by intro j; fin_cases j <;> rfl
    simp [polygonMap,edge,flat]
  rw [← e]
  apply PairArc.projected_loop _ K.continuous K.periodic
  intro x hx y hy eq
  apply K.embedded hx hy
  ext i
  fin_cases i
  · exact (zero x).trans (zero y).symm
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq

theorem round_triangle :
    ∃ v : Fin 3 → Space, Function.Injective (polygonMap v) ∧
      AmbientIsotopic roundCircle (range (polygonMap v)) :=
  ⟨triangle,triangle_embedding,AmbientIsotopic.symm triangle_unknot⟩

theorem HomeomorphicCircle.tame {K : Knot} (h : HomeomorphicCircle (range K.curve)) : IsTame K := by
  obtain ⟨H,e⟩ := h
  obtain ⟨v,inj,G,_,_,_,im⟩ := round_triangle
  refine ⟨0,v,H.trans (G 1),inj,?_⟩
  rw [← im,← e,image_image]
  rfl

end
end Tame
end

/-! ## Intrexagon.MatchCone -/
section

/-! # Extending a prescribed sphere map over a ball while fixing marked radii -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v t l ε : ℝ} {e f : Plane → R3} {g k : R3 → Sphere} {h : Sphere → Sphere}
  {x y : R3} {z : Plane}

def ax (s : ℝ) : R3 := (s,0)
abbrev axis := ax '' spanI

theorem ax_mem (i : t ∈ spanI) : ax t ∈ box :=
  box_iff.mpr ⟨i,inner_slab zero_inner⟩

theorem ax_pole (i : |t| = 1) : ax t ∈ cube := by simp [ax,Prod.norm_mk,i]

theorem axis_sub : axis ⊆ box := image_subset_iff.mpr fun _ i => ax_mem i

theorem minus : ax (-1) ∈ cube := ax_pole (by norm_num)
theorem plus : ax 1 ∈ cube := ax_pole abs_one

theorem box_compact : IsCompact box := isCompact_closedBall _ _

namespace Cone
open NormedSpace
variable {f g : R3 → R3}

theorem unit (i : x ∈ cube) : dir x = x := normalize_eq_self_of_norm_eq_one (cube_iff.mp i)
theorem edge (f : R3 → R3) : EqOn (extend f) f cube := by
  intro x i
  rw [extend,unit i,cube_iff.mp i,one_smul]

theorem whole (p : Fit f cube cube) : Fit (extend f) box box := by
  let g := invFunOn f cube
  have k := p.inverse cube_compact
  have a : LeftInverse (extend g) (extend f) := extend_left p.maps (fun _ m => p.left m)
  have b : LeftInverse (extend f) (extend g) := extend_left k.maps (fun _ m => p.right m)
  have m {u : R3 → R3} (q : Fit u cube cube) : MapsTo (extend u) box box := by
    intro x i
    simpa [box,extend_norm q.maps x] using (show ‖x‖ ≤ 1 by simpa using i)
  exact ⟨(extend_cont p.cont (fun x => (extend_norm p.maps x).le)).continuousOn,
    m p,a.injective.injOn,fun x i => ⟨_,m k i,b x⟩⟩

theorem axial (u : f (ax (-1)) = ax (-1)) (v : f (ax 1) = ax 1) (t) :
    extend f (ax t) = ax t := by
  by_cases e : ax t = 0
  · rw [e,extend_zero]
  have n : (dir (ax t)).2 = 0 := by simp [dir,NormedSpace.normalize,ax]
  have h := cube_iff.mp (dir_mem e)
  rw [Prod.norm_def,n,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs] at h
  have l : f (dir (ax t)) = dir (ax t) := by
    rcases (abs_eq one_pos.le).mp h with a|a
    · rwa [show dir (ax t) = ax 1 from Prod.ext a n]
    rwa [show dir (ax t) = ax (-1) from Prod.ext a n]
  rw [extend,l]
  exact norm_smul_normalize _

end Cone
end
end Tame.Matching
end

/-! ## Intrexagon.MatchFrame -/
section

/-! # A matched ball and a model with a distinguished diameter -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u t l r : ℝ} {X A B I O : Set Sphere}
  {w g : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}

abbrev Model (g : R3 → Sphere) := Fit g box (g '' box)
abbrev arc (K : Knot) (a b : ℝ) := onK K '' Icc a b

structure Frame (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O : Set Sphere) (a b : ℝ) (g : R3 → Sphere) (h : Sphere → Sphere) : Prop where
  cell : Cell K H S I O a b
  model : Model g
  total : Fit h (closure I) (g '' box)
  border : Fit h (surface S) (g '' cube)
  left : h (onK K a) = g (ax (-1))
  right : h (onK K b) = g (ax 1)

theorem model_comp {p : R3 → R3} (i : Model g) (c : ContinuousOn p box)
    (j : InjOn p box) (m : MapsTo p box box) : Model (g ∘ p) :=
  Fit.inclusion (i.cont.comp c m) (i.inj.comp j m)

theorem on_boundary (m : Model g) : Fit g cube (g '' cube) := m.restrict cube_box

theorem change_model (p : Fit w cube X) (q : Model g) (b : Fit h X (g '' cube)) :
    ∃ G : R3 → Sphere, Fit G box (g '' box) ∧
      (∀ y ∈ cube, G y = h (w y)) ∧
      ((∀ y ∈ ({ax (-1),ax 1} : Set R3), h (w y) = g y) → ∀ t, G (ax t) = g (ax t)) := by
  let F := invFunOn g cube ∘ h ∘ w
  have u : Fit F cube cube :=
    ((on_boundary q).inverse cube_compact).comp (b.comp p)
  have eq (x) (i : x ∈ cube) : g (F x) = h (w x) := (on_boundary q).right (b.maps (p.maps i))
  refine ⟨g ∘ Poly.extend F,q.comp (Cone.whole u),fun y i => ?_,fun z t => ?_⟩
  · rw [comp_apply,Cone.edge _ i,eq _ i]
  have a : F (ax (-1)) = ax (-1) := (on_boundary q).inj (u.maps minus) minus
    ((eq _ minus).trans (z _ (by simp)))
  have c : F (ax 1) = ax 1 := (on_boundary q).inj (u.maps plus) plus
    ((eq _ plus).trans (z _ (by simp)))
  rw [comp_apply,Cone.axial a c]

theorem fill_ball (p : Cell K H S I O a b) (q : Model g) (u : Fit h (surface S) (g '' cube)) :
    ∃ j, Fit j (closure I) (g '' box) ∧ EqOn j h (surface S) := by
  obtain ⟨w,i,t,_⟩ := p.standard.chart p.split
  obtain ⟨G,A,B,_⟩ := change_model t q u
  refine ⟨G ∘ invFunOn w box,A.comp (i.inverse box_compact),?_⟩
  intro x m
  obtain ⟨y,n,rfl⟩ := t.onto m
  rw [comp_apply,i.left (cube_box n),B _ n]

end
end Tame.Matching
end

/-! ## Intrexagon.MatchHalves -/
section

/-! # Cutting the model cube and its marked diameter in half -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v : ℝ} {e : Plane → R3} {h j : Sphere → Sphere} {x y : R3} {z : Plane}

def lo (x : R3) : R3 := ((x.1-1)/2,x.2)
def hi (x : R3) : R3 := ((1-x.1)/2,x.2)
def rev (x : R3) : R3 := (-x.1,x.2)

theorem lo_cont : Continuous lo := by unfold lo; fun_prop
theorem hi_cont : Continuous hi := by unfold hi; fun_prop
theorem rev_cont : Continuous rev := by unfold rev; fun_prop

theorem lo_inj : Injective lo := by
  intro x y e
  have a : (x.1-1)/2 = (y.1-1)/2 := congrArg Prod.fst e
  exact Prod.ext (by linarith) (by have v := congrArg Prod.snd e; exact v)

theorem hi_inj : Injective hi := by
  intro x y e
  have a : (1-x.1)/2 = (1-y.1)/2 := congrArg Prod.fst e
  exact Prod.ext (by linarith) (by have v := congrArg Prod.snd e; exact v)

theorem rev_rev (x) : rev (rev x) = x := by simp [rev]
theorem rev_fit {D : Set R3} (u : MapsTo rev D D) : Fit rev D D :=
  ⟨rev_cont.continuousOn,u,(show Involutive rev from rev_rev).injective.injOn,
    fun _ i => ⟨_,u i,rev_rev _⟩⟩

theorem rev_cube : Fit rev cube cube := rev_fit fun x m => by
  simpa [cube,rev,Prod.norm_def] using m

theorem rev_box : Fit rev box box := rev_fit fun x m => by
  simpa [box,rev,Prod.norm_def] using m

theorem lo_fit : Fit lo box (lo '' box) := Fit.inclusion lo_cont.continuousOn lo_inj.injOn
theorem hi_fit : Fit hi box (hi '' box) := Fit.inclusion hi_cont.continuousOn hi_inj.injOn

theorem rev_axis : rev '' axis = axis := by
  have a : MapsTo rev axis axis := by
    rintro _ ⟨s,⟨i,j⟩,rfl⟩
    exact ⟨-s,⟨by linarith,by linarith⟩,rfl⟩
  exact Subset.antisymm a.image_subset fun x i => ⟨_,a i,rev_rev _⟩

/-- Cutting in the first coordinate works both for the ball and for its diameter. -/
private theorem cover_slices (B : Set Plane) :
    lo '' (spanI ×ˢ B) ∪ hi '' (spanI ×ˢ B) = spanI ×ˢ B := by
  apply Subset.antisymm
  · rintro _ (⟨x,⟨⟨a,b⟩,h⟩,rfl⟩ | ⟨x,⟨⟨a,b⟩,h⟩,rfl⟩) <;>
      exact ⟨⟨by dsimp [lo,hi]; linarith,by dsimp [lo,hi]; linarith⟩,h⟩
  rintro x ⟨⟨a,b⟩,h⟩
  rcases le_total x.1 0 with i|i
  · exact Or.inl ⟨(2*x.1+1,x.2),⟨⟨by dsimp; linarith,by dsimp; linarith⟩,h⟩,
      Prod.ext (by dsimp [lo]; ring) rfl⟩
  exact Or.inr ⟨(1-2*x.1,x.2),⟨⟨by dsimp; linarith,by dsimp; linarith⟩,h⟩,
      Prod.ext (by dsimp [hi]; ring) rfl⟩

theorem cover_box : lo '' box ∪ hi '' box = box := by
  rw [show box = spanI ×ˢ slab from Set.ext fun _ => box_iff,cover_slices]

theorem lo_box : MapsTo lo box box :=
  mapsTo_iff_image_subset.mpr (subset_union_left.trans cover_box.subset)

theorem hi_box : MapsTo hi box box :=
  mapsTo_iff_image_subset.mpr (subset_union_right.trans cover_box.subset)

theorem cover_axis : lo '' axis ∪ hi '' axis = axis := by
  have a : axis = spanI ×ˢ ({0} : Set Plane) := by
    ext ⟨x,y⟩
    simp [axis,ax,eq_comm]
  rw [a,cover_slices]

theorem overlap_box (i : x ∈ box) (j : y ∈ box) (e : lo x = hi y) :
    x = y ∧ ∃ z ∈ slab, x = (1,z) := by
  have a := (box_iff.mp i).1.2
  have b := (box_iff.mp j).1.2
  have c : (x.1-1)/2 = (1-y.1)/2 := congrArg Prod.fst e
  exact ⟨Prod.ext (by linarith) (by have v := congrArg Prod.snd e; exact v),x.2,(box_iff.mp i).2,Prod.ext (by dsimp; linarith) rfl⟩

theorem lo_rest (z) : lo (Square.rest z) = Poly.down z := by
  refine Prod.ext ?_ rfl
  simp only [lo,Square.rest,down,halfShell]; ring

theorem hi_rest (z) : hi (Square.rest z) = Poly.up z := by
  refine Prod.ext ?_ rfl
  simp only [hi,Square.rest,Poly.up,halfShell]; ring

end
end Tame.Matching
end

/-! ## Intrexagon.MatchCentered -/
section

/-! # Coordinates on the three disks with the marked points at their centers -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {H : Space ≃ₜ R3} {a b u v t r : ℝ} {L P : Set Sphere} {d e f : Plane → R3}
  {w g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {d' e' : Plane → R3}

structure Centered (d : Plane → R3) (x : R3) (d' : Plane → R3) : Prop where
  disk : Disk d'
  panel_eq : panel d' = panel d
  face_eq : face d' = face d
  same : EqOn d' d Poly.edge
  center : d' 0 = x

theorem center (p : Disk d) (m : x ∈ face d) : ∃ d', Centered d x d' := by
  obtain ⟨u,n,rfl⟩ := m
  obtain ⟨F,h,j⟩ := Square.move n
  have eq : F 0 = u := by simpa using j.eq_of_nhds
  have im : F '' Poly.inner = Poly.inner := Subset.antisymm
    (image_subset_iff.mpr fun _ m => h.preserve m)
    (fun _ m => ⟨_,h.symm.preserve m,F.apply_symm_apply _⟩)
  exact ⟨d ∘ F,
    ⟨p.cont.comp F.continuous.continuousOn h.slab,p.inj.comp F.injective.injOn h.slab,
     p.pl.comp (h.pl.mono (subset_univ _)) h.slab⟩,
    by rw [panel,panel,image_comp,h.fit.image],
    by rw [face,face,image_comp,im],
    fun x i => congrArg d (h.rim i),congrArg d eq⟩

theorem Centered.pair (p : Pair d e) (s : Centered d x d') (t : Centered e y e') : Pair d' e' :=
  ⟨s.disk,t.disk,s.same.trans (p.eq.trans t.same.symm),
    (show Disjoint (face d') (face e') by rw [s.face_eq,t.face_eq]; exact p.dis)⟩

structure Half (H : Space ≃ₜ R3) (d f : Plane → R3) (L : Set Sphere)
    (w : R3 → Sphere) : Prop where
  total : Fit w box (closure L)
  border : Fit w cube (pane H f ∪ pane H d)
  lid : ∀ z ∈ slab, w (1,z) = place H (f z)
  back : ∀ z ∈ slab, w (Square.rest z) = place H (d z)

theorem half_chart (p : Pair f d) (s : Split (pane H f ∪ pane H d) L P) :
    ∃ w, Half H d f L w := by
  obtain ⟨g,a,b⟩ := Square.cylinder.toPair.map_on p
  obtain ⟨c,h,i,n⟩ := Square.cylinder.toPair.transport p a b
  rw [← Square.cylinder.union] at c h i n
  have v : Param g (panel f ∪ panel d) := ⟨c,i,h,n⟩
  have m : place H '' (panel f ∪ panel d) = pane H f ∪ pane H d := image_union _ _ _
  obtain ⟨w,t,u⟩ := fill v (show Split (place H '' (panel f ∪ panel d)) L P by rwa [m])
  have e : w '' cube = pane H f ∪ pane H d := by rw [u.image_eq,image_comp,n,m]
  have w' : Fit w cube (pane H f ∪ pane H d) := e ▸ t.full.restrict cube_box
  exact ⟨w,t.full,w',fun z r => (u (top_mem r)).trans (congrArg _ (a _ r)),
    fun z r => (u (Square.cylinder.right (mem_image_of_mem _ r))).trans (congrArg _ (b _ r))⟩

theorem Half.low (p : Half H d f L w) : w (ax (-1)) = place H (d 0) := by
  have a := p.back 0 (inner_slab zero_inner)
  have k := Square.rest_half (inner_slab zero_inner)
  simp only [Square.half,smul_zero] at k
  rw [k] at a
  exact a

theorem Half.high (p : Half H d f L w) : w (ax 1) = place H (f 0) :=
  p.lid 0 (inner_slab zero_inner)

end
end Tame.Matching
end

/-! ## Intrexagon.MatchUnion -/
section

/-! # Combining the two sphere fillings along the prescribed disk -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {A B I L R : Set Sphere} {d e f : Plane → R3} {w k : R3 → Sphere} {h j : Sphere → Sphere}
  {x y : R3} {z : Plane}
open Tame.Cut
variable {w₁ w₂ : R3 → Sphere}

theorem common_map (p : Half H d f L w₁) (q : Half H e f R w₂)
    (m : closure L ∩ closure R = pane H f) (n : closure L ∪ closure R = closure I) :
    ∃ w, Fit w box (closure I) ∧ EqOn (w ∘ lo) w₁ box ∧ EqOn (w ∘ hi) w₂ box := by
  let u := w₁ ∘ invFunOn lo box
  let v := w₂ ∘ invFunOn hi box
  have a : Fit u (lo '' box) (closure L) := p.total.comp (lo_fit.inverse box_compact)
  have b : Fit v (hi '' box) (closure R) := q.total.comp (hi_fit.inverse box_compact)
  have c {x} (i : x ∈ box) : u (lo x) = w₁ x := congrArg w₁ (lo_fit.left i)
  have l {x} (i : x ∈ box) : v (hi x) = w₂ x := congrArg w₂ (hi_fit.left i)
  have r : EqOn u v ((lo '' box) ∩ (hi '' box)) := by
    rintro _ ⟨⟨x,i,rfl⟩,y,j,h⟩
    obtain ⟨rfl,z,k,rfl⟩ := overlap_box i j h.symm
    exact (c i).trans ((p.lid _ k).trans ((q.lid _ k).symm.trans
      ((l i).symm.trans (congrArg v h))))
  have s : closure L ∩ closure R ⊆ u '' ((lo '' box) ∩ (hi '' box)) := by
    rw [m]
    rintro _ ⟨_,⟨z,i,rfl⟩,rfl⟩
    have h := cube_box (top_mem i)
    exact ⟨_,⟨mem_image_of_mem _ h,⟨_,h,rfl⟩⟩,(c h).trans (p.lid _ i)⟩
  obtain ⟨w,h,x,y⟩ := a.glue b (box_compact.image lo_cont).isClosed
    (box_compact.image hi_cont).isClosed r s
  rw [cover_box,n] at h
  exact ⟨w,h,fun _ i => (x (mem_image_of_mem _ i)).trans (c i),
    fun _ i => (y (mem_image_of_mem _ i)).trans (l i)⟩

theorem common_border (p : Half H d f L w₁) (q : Half H e f R w₂)
    (m : EqOn (w ∘ lo) w₁ box) (n : EqOn (w ∘ hi) w₂ box) :
    w '' cube = pane H d ∪ pane H e := by
  have low (z) (i : z ∈ slab) : w (down z) = place H (d z) := by
    rw [← lo_rest]
    exact (m (cube_box (Square.cylinder.right (mem_image_of_mem _ i)))).trans (p.back z i)
  have high (z) (i : z ∈ slab) : w (Poly.up z) = place H (e z) := by
    rw [← hi_rest]
    exact (n (cube_box (Square.cylinder.right (mem_image_of_mem _ i)))).trans (q.back z i)
  rw [cover_cube,image_union,union_comm,pane,pane,panel,panel,image_image,image_image,image_image,image_image]
  exact congrArg₂ (· ∪ ·) (image_congr low) (image_congr high)

structure Aligned (K : Knot) (S : Set Space) (I L R A B : Set Sphere) (a t b : ℝ)
    (w : R3 → Sphere) : Prop where
  full : Fit w box (closure I)
  border : Fit w cube (surface S)
  low : Fit (w ∘ lo) box (closure L)
  low_side : Fit (w ∘ lo) cube A
  high : Fit (w ∘ hi) box (closure R)
  high_side : Fit (w ∘ hi) cube B
  start : w (ax (-1)) = onK K a
  middle : w (ax 0) = onK K t
  finish : w (ax 1) = onK K b

theorem align (p : Half H d f L w₁) (q : Half H e f R w₂)
    (m : closure L ∩ closure R = pane H f) (n : closure L ∪ closure R = closure I)
    (s : pane H d ∪ pane H e = surface S)
    (a₀ : d 0 = H (K.curve a)) (t₀ : f 0 = H (K.curve t)) (b₀ : e 0 = H (K.curve b)) :
    ∃ w, Aligned K S I L R (pane H f ∪ pane H d) (pane H f ∪ pane H e) a t b w := by
  obtain ⟨w,h,u,v⟩ := common_map p q m n
  have l := (common_border p q u v).trans s
  refine ⟨w,h,l ▸ h.restrict cube_box,p.total.congr u.symm,
    p.border.congr (u.mono cube_box).symm,q.total.congr v.symm,
    q.border.congr (v.mono cube_box).symm,?_,?_,?_⟩
  · rw [← show lo (ax (-1)) = ax (-1) by norm_num [lo,ax]]
    exact (u (cube_box minus)).trans (p.low.trans (by rw [a₀,place_apply]))
  · rw [← show lo (ax 1) = ax 0 by norm_num [lo,ax]]
    exact (u (cube_box plus)).trans (p.high.trans (by rw [t₀,place_apply]))
  rw [← show hi (ax (-1)) = ax 1 by norm_num [hi,ax]]
  exact (v (cube_box minus)).trans (q.low.trans (by rw [b₀,place_apply]))

end
end Tame.Matching
end

/-! ## Intrexagon.MatchDivide -/
section

/-! # An aligned division in the middle half of each source interval -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b v t l r : ℝ}
  {I O L R P Q : Set Sphere} {d e f : Plane → R3} {w k : R3 → Sphere} {h j : Sphere → Sphere}
  {x : R3}
open Tame.Cut
variable {d' e' f' : Plane → R3}
variable {w₁ w₂ : R3 → Sphere}

theorem Centered.pane_eq (p : Centered d x d') (H : Space ≃ₜ R3) : pane H d' = pane H d := by
  rw [pane,pane,p.panel_eq]

theorem cut_aligned (p : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q) :
    ∃ w, Aligned K S I L R (surface (Piece H f d)) (surface (Piece H f e)) a t b w := by
  obtain ⟨d',c⟩ := center p.cap.a p.mark
  obtain ⟨e',k⟩ := center p.cap.b p.next
  obtain ⟨f',j⟩ := center p.disk p.middle
  have l := q.left
  have r := q.right
  rw [union_comm,← j.pane_eq H,← c.pane_eq H] at l
  rw [union_comm,← j.pane_eq H,← k.pane_eq H] at r
  obtain ⟨w₁,s⟩ := half_chart (Centered.pair p.front.toPair j c) l
  obtain ⟨w₂,h⟩ := half_chart (Centered.pair p.swap.front.toPair j k) r
  have m : pane H d' ∪ pane H e' = surface S := by
    rw [c.pane_eq H,k.pane_eq H,← place_image H S,p.cap.union,image_union]
  rw [piece_eq,piece_eq,union_comm (pane H d),union_comm (pane H e),
    ← j.pane_eq H,← c.pane_eq H,← k.pane_eq H]
  exact align s h (q.meet.trans (j.pane_eq H).symm) q.cover m c.center j.center k.center

structure Division (K : Knot) (H : Space ≃ₜ R3) (S S₁ S₂ : Set Space)
    (I L R P Q : Set Sphere) (a t b : ℝ) (w : R3 → Sphere) : Prop where
  left : Cell K H S₁ L P a t
  right : Cell K H S₂ R Q t b
  bound₁ : t-a ≤ 3/4*(b-a)
  bound₂ : b-t ≤ 3/4*(b-a)
  cover : closure L ∪ closure R = closure I
  seam : closure L ∩ closure R ⊆ surface S₁ ∩ surface S₂
  old : surface S ⊆ surface S₁ ∪ surface S₂
  aligned : Aligned K S I L R (surface S₁) (surface S₂) a t b w

theorem divide (s : Cell K H S I O a b) (p : ∀ t, View.BoxAt K t) :
    ∃ J S₁ S₂ L R P Q t w, Division K J S S₁ S₂ I L R P Q a t b w := by
  have h := s.lt
  obtain ⟨t,⟨m,n⟩,J,d,e,f,L,P,R,Q,_,_,_,i,l,r,q⟩ :=
    s.divide_fixed p (View.links_fence s.links) (l:=(3*a+b)/4) (r:=(a+3*b)/4) (by linarith) (by linarith) (by linarith)
  obtain ⟨w,v⟩ := cut_aligned i q
  refine ⟨J,_,_,_,_,_,_,t,w,l,r,by linarith,by linarith,q.cover,?_,?_,v⟩
  · rw [q.meet,piece_eq,piece_eq]
    exact subset_inter subset_union_right subset_union_right
  rw [piece_eq,piece_eq,← place_image J S,i.cap.union,image_union]
  exact union_subset_union subset_union_left subset_union_left

end
end Tame.Matching
end

/-! ## Intrexagon.MatchSplit -/
section

/-! # Replacing one matched ball by two while fixing its boundary -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T : Set Space} {a b u v t l r : ℝ}
  {Y A I O L R P Q : Set Sphere} {d e : Plane → R3} {w g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
variable {S₁ S₂ : Set Space} {g₁ g₂ : R3 → Sphere}

theorem transfer {V : Set R3} {α : R3 → R3}
    (p : Fit h (closure I) Y) (z : Fit w box (closure I))
    (l : Fit (w ∘ α) V A) (m : MapsTo α V box)
    (e : EqOn (h ∘ w) g box) :
    Fit h A ((g ∘ α) '' V) := by
  have i : A ⊆ closure I := by
    rw [← l.image]
    exact image_subset_iff.mpr fun _ u => z.maps (m u)
  have q : h '' A = (g ∘ α) '' V := by
    rw [← l.image,image_image]
    exact image_congr fun _ u => e (m u)
  exact q ▸ p.restrict i

theorem per_cell {α : R3 → R3}
    (p : Cell K J T L P u v) (i : Fit h (closure I) Y) (z : Fit w box (closure I))
    (e : EqOn (h ∘ w) g box) (q : Model g)
    (c : Continuous α) (d : Injective α) (m : MapsTo α box box)
    (a : Fit (w ∘ α) box (closure L)) (b : Fit (w ∘ α) cube (surface T))
    (l : w (α (ax (-1))) = onK K u) (r : w (α (ax 1)) = onK K v) :
    Frame K J T L P u v (g ∘ α) h := by
  refine ⟨p,model_comp q c.continuousOn d.injOn m,transfer i z a m e,
    transfer i z b (m.mono_left cube_box) e,?_,?_⟩
  · rw [← l]
    exact e (m (cube_box minus))
  rw [← r]
  exact e (m (cube_box plus))

theorem Division.frames (D : Division K J S S₁ S₂ I L R P Q a t b w) (p : Frame K H S I O a b g h) :
    ∃ G j, Frame K J S₁ L P a t (G ∘ lo) j ∧ Frame K J S₂ R Q t b (G ∘ hi ∘ rev) j ∧
      Fit j (closure I) (g '' box) ∧ EqOn j h (surface S) ∧ ∀ x, G (ax x) = g (ax x) := by
  have z := D.aligned
  obtain ⟨G,j,r,m⟩ := change_model z.border p.model p.border
  have v := m (by
    rintro _ (rfl|e)
    · rw [z.start,p.left]
    rw [mem_singleton_iff] at e
    rw [e,z.finish,p.right])
  let H' := G ∘ invFunOn w box
  have u : Fit H' (closure I) (g '' box) := j.comp (z.full.inverse box_compact)
  have k : EqOn (H' ∘ w) G box := fun _ i => congrArg G (z.full.left i)
  have l : Model G := Fit.inclusion j.cont j.inj
  have a₁ := per_cell D.left u z.full k l lo_cont lo_inj lo_box z.low z.low_side
    (by rw [show lo (ax (-1)) = ax (-1) by norm_num [lo,ax],z.start])
    (by rw [show lo (ax 1) = ax 0 by norm_num [lo,ax],z.middle])
  have a₂ := per_cell (α:=hi ∘ rev) D.right u z.full k l (hi_cont.comp rev_cont)
    (hi_inj.comp (show Involutive rev from rev_rev).injective) (hi_box.comp rev_box.maps)
    (z.high.comp rev_box) (z.high_side.comp rev_cube)
    (by rw [show (hi ∘ rev) (ax (-1)) = ax 0 by norm_num [hi,rev,ax],z.middle])
    (by rw [show (hi ∘ rev) (ax 1) = ax 1 by norm_num [hi,rev,ax],z.finish])
  refine ⟨G,H',a₁,a₂,u,?_,v⟩
  intro x i
  obtain ⟨y,n,rfl⟩ := z.border.onto i
  exact (k (cube_box n)).trans (r _ n)

end
end Tame.Matching
end

/-! ## Intrexagon.MatchRadius -/
section

/-! # A continuous radius equal to one exactly on the prescribed end disks -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b v t r : ℝ} {d e : Plane → R3} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open NormedSpace
variable {ρ : R3 → ℝ} {C : Set R3} {s : ℝ}

structure Radius (ρ : R3 → ℝ) (C : Set R3) (r : ℝ) : Prop where
  cont : Continuous ρ
  pos : ∀ x, 0 < ρ x
  le : ∀ x, ρ x ≤ 1
  fixed : ∀ x, ρ x = 1 ↔ x ∈ C
  width : ∀ x, ρ x * ‖x.2‖ ≤ r
  neg : ax (-1) ∈ C
  plus : ax 1 ∈ C

theorem radius (p : 0 < r) (c : IsClosed C) (a : ax (-1) ∈ C) (b : ax 1 ∈ C)
    (n : ∀ x ∈ C, ‖x.2‖ ≤ r) : ∃ ρ, Radius ρ C r := by
  let d (x : R3) := max r ‖x.2‖ + infDist x C
  have q : Continuous d :=
    (continuous_const.max continuous_snd.norm).add (continuous_infDist_pt C)
  have i (x) : max r ‖x.2‖ ≤ d x := le_add_of_nonneg_right infDist_nonneg
  have j (x) : r ≤ d x := (le_max_left _ _).trans (i x)
  have z (x) := p.trans_le (j x)
  refine ⟨fun x => r / d x,continuous_const.div q (fun x => (z x).ne'),
    fun x => div_pos p (z x),fun x => (div_le_one (z x)).mpr (j x),?_,?_,a,b⟩
  · intro x
    rw [div_eq_one_iff_eq (z x).ne']
    constructor
    · intro h
      rw [c.mem_iff_infDist_zero ⟨_,a⟩]
      unfold d at h
      exact le_antisymm (by linarith [le_max_left r ‖x.2‖]) infDist_nonneg
    intro h
    simp [d,infDist_zero_of_mem h,max_eq_left (n _ h)]
  intro x
  exact (mul_le_mul_of_nonneg_left ((le_max_right r _).trans (i x))
    (div_pos p (z x)).le).trans_eq (div_mul_cancel₀ _ (z x).ne')

def shrink (ρ : R3 → ℝ) (x : R3) : R3 := ρ (dir x) • x

theorem ray (i : x ∈ cube) (p : 0 ≤ t) : ‖t • x‖ = t := by
  rw [norm_smul_of_nonneg p,cube_iff.mp i,mul_one]

theorem ray_in (i : x ∈ cube) (p : t ∈ times) : t • x ∈ box := by
  rw [box,mem_closedBall,dist_zero_right,ray i p.1]
  exact p.2

theorem read_ray (i : x ∈ cube) (p : 0 < t) : dir (t • x) = x :=
  (normalize_smul_of_pos p x).trans (Cone.unit i)

theorem ray_eq (i : x ∈ cube) (j : y ∈ cube) (p : 0 < t) (q : 0 < s)
    (e : t • x = s • y) : x = y ∧ t = s :=
  ⟨(read_ray i p).symm.trans ((congrArg dir e).trans (read_ray j q)),
    (ray i p.le).symm.trans ((congrArg norm e).trans (ray j q.le))⟩

theorem coordinates (m : x ∈ box) : ∃ v ∈ cube, ∃ t ∈ times, t • v = x := by
  by_cases e : x = 0
  · exact ⟨_,plus,0,start_time,by rw [zero_smul,e]⟩
  exact ⟨_,dir_mem e,‖x‖,⟨norm_nonneg _,by simpa using m⟩,norm_smul_normalize _⟩

end
end Tame.Matching
end

/-! ## Intrexagon.MatchShrink -/
section

/-! # A thinner model ball with the same distinguished diameter -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a u t r ε : ℝ} {e : Plane → R3} {g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3}
open NormedSpace
variable {ρ : R3 → ℝ} {C : Set R3}

theorem shrink_zero (ρ) : shrink ρ 0 = 0 := smul_zero _

namespace Radius
variable (p : Radius ρ C r)
include p

omit p in
theorem shrink_eq (ρ) : shrink ρ = extend (fun y => ρ y • y) := by
  funext x
  rw [shrink,extend,smul_comm,dir,norm_smul_normalize]

theorem norm_le (x) : ‖shrink ρ x‖ ≤ ‖x‖ := by
  rw [shrink,norm_smul_of_nonneg (p.pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.le _)

theorem maps : MapsTo (shrink ρ) box box := by
  intro x m
  rw [box,mem_closedBall,dist_zero_right]
  exact (p.norm_le x).trans (by simpa using m)

theorem continuous : Continuous (shrink ρ) := by
  rw [shrink_eq]
  apply extend_cont (f := fun x => ρ x • x) (p.cont.smul continuous_id).continuousOn
  rw [← shrink_eq]
  exact p.norm_le

theorem direction (x) : dir (shrink ρ x) = dir x := normalize_smul_of_pos (p.pos _) _

theorem inj : Injective (shrink ρ) := by
  intro x y e
  have h := p.direction x
  rw [e,p.direction] at h
  rw [shrink,shrink,h] at e
  exact (smul_right_inj (p.pos _).ne').mp e

theorem model (q : Model g) : Model (g ∘ shrink ρ) :=
  model_comp q p.continuous.continuousOn p.inj.injOn p.maps

omit p in
theorem cube_eq (i : x ∈ cube) : shrink ρ x = ρ x • x := by rw [shrink,Cone.unit i]

omit p in
theorem rays (i : x ∈ cube) (j : 0 ≤ t) : shrink ρ (t • x) = (ρ x * t) • x := by
  rcases j.eq_or_lt with e|e
  · rw [← e,zero_smul,shrink_zero,mul_zero,zero_smul]
  rw [shrink,read_ray i e,smul_smul]

theorem thin (i : x ∈ box) : ‖(shrink ρ x).2‖ ≤ r := by
  obtain ⟨y,j,t,k,rfl⟩ := coordinates i
  rw [rays j k.1,Prod.smul_snd,norm_smul_of_nonneg (mul_nonneg (p.pos _).le k.1)]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p.pos _).le k.2)
    (norm_nonneg _)).trans (p.width _)

theorem axis_eq (t) : shrink ρ (ax t) = ax t := by
  rw [shrink_eq]
  apply Cone.axial
  · rw [(p.fixed _).mpr p.neg,one_smul]
  rw [(p.fixed _).mpr p.plus,one_smul]

theorem surface (q : Model g) (i : x ∈ cube) :
    g x ∈ (g ∘ shrink ρ) '' cube ↔ x ∈ C := by
  constructor
  · rintro ⟨y,j,h⟩
    have e := q.inj (p.maps (cube_box j)) (cube_box i) h
    rw [cube_eq j] at e
    obtain ⟨rfl,u⟩ := ray_eq j i (p.pos _) one_pos (e.trans (one_smul ℝ x).symm)
    exact (p.fixed _).mp u
  intro m
  exact ⟨x,i,by rw [comp_apply,cube_eq i,(p.fixed _).mpr m,one_smul]⟩

end Radius
end
end Tame.Matching
end

/-! ## Intrexagon.MatchShell -/
section

/-! # The region swept out between the original and shrunken model spheres -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v t l r : ℝ} {B : Set Sphere} {M : Set R3} {d e f : Plane → R3}
  {w g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open NormedSpace
variable {ρ : R3 → ℝ} {C : Set R3} {s : ℝ}

def rate (ρ : R3 → ℝ) (x : R3) (t : ℝ) := 1-t*(1-ρ x)
def run (ρ : R3 → ℝ) (p : R3 × ℝ) := rate ρ p.1 p.2 • p.1
abbrev trace (ρ : R3 → ℝ) (g : R3 → Sphere) := (g ∘ run ρ) '' (cube ×ˢ times)

theorem run_first (ρ x) : run ρ (x,0) = x := by simp [run,rate]
theorem run_last (i : x ∈ cube) : run ρ (x,1) = shrink ρ x := by
  simp [run,rate,Radius.cube_eq i]

theorem rate_eq (x : R3) : rate ρ x t = rate ρ x s ↔ t = s ∨ ρ x = 1 := by
  rw [rate,rate,sub_right_inj]
  constructor
  · intro h
    exact or_iff_not_imp_right.mpr fun n => mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm n)) h
  rintro (rfl|h) <;> simp_all

namespace Radius
variable (p : Radius ρ C r)
include p

theorem rate_bounds (x) (i : t ∈ times) : rate ρ x t ∈ Icc (ρ x) 1 := by
  unfold rate
  constructor <;> nlinarith [i.1,i.2,p.le x]

theorem run_maps : MapsTo (run ρ) (cube ×ˢ times) box := by
  rintro ⟨x,t⟩ ⟨a,b⟩
  exact ray_in a ⟨(p.pos _).le.trans (p.rate_bounds x b).1,(p.rate_bounds x b).2⟩

theorem between (q : Model g) :
    ∃ f, Between (g '' cube) ((g ∘ shrink ρ) '' cube) (trace ρ g) f := by
  have c : Continuous (run ρ) := by have h := p.cont; unfold run rate; fun_prop
  apply Between.param (p:=g ∘ run ρ) (B:=cube) (M:=fun x => ρ x = 1)
    cube_compact (q.cont.comp c.continuousOn p.run_maps)
    (image_congr fun x _ => congrArg g (run_first ρ x))
    (image_congr fun x i => congrArg g (run_last i)) rfl
  intro x m y n s i t j
  have a : 0 < rate ρ x s := (p.pos _).trans_le (p.rate_bounds x i).1
  have b : 0 < rate ρ y t := (p.pos _).trans_le (p.rate_bounds y j).1
  rw [comp_apply,comp_apply,q.inj.eq_iff (p.run_maps ⟨m,i⟩) (p.run_maps ⟨n,j⟩)]
  constructor
  · intro e
    obtain ⟨rfl,k⟩ := ray_eq m n a b e
    exact ⟨rfl,(rate_eq x).mp k⟩
  rintro ⟨rfl,d⟩
  exact congrArg (fun r : ℝ => r • x) ((rate_eq x).mpr d)

theorem inside_ray (m : x ∈ cube) (n : t ∈ times) (i : t ≤ ρ x) :
    t • x ∈ shrink ρ '' box := by
  have a : t/ρ x ∈ times := ⟨div_nonneg n.1 (p.pos _).le,(div_le_one (p.pos _)).mpr i⟩
  exact ⟨_,ray_in m a,by rw [rays m a.1,mul_div_cancel₀ _ (p.pos _).ne']⟩

omit p in
theorem swept_ray (m : x ∈ cube) (n : t ∈ times) (i : ρ x ≤ t) :
    t • x ∈ run ρ '' (cube ×ˢ times) := by
  have a : Continuous (rate ρ x) := by unfold rate; fun_prop
  have b : t ∈ Icc (rate ρ x 1) (rate ρ x 0) := by simpa [rate] using And.intro i n.2
  obtain ⟨s,u,h⟩ := intermediate_value_Icc' zero_le_one a.continuousOn b
  exact ⟨(x,s),⟨m,u⟩,by rw [run]; exact congrArg (fun r : ℝ => r • x) h⟩

theorem cover (g : R3 → Sphere) :
    trace ρ g ∪ (g ∘ shrink ρ) '' box = g '' box := by
  rw [trace,image_comp,image_comp,← image_union]
  apply congrArg (image g)
  refine Subset.antisymm (union_subset p.run_maps.image_subset p.maps.image_subset) ?_
  intro y i
  obtain ⟨x,m,t,n,rfl⟩ := coordinates i
  exact (le_total (ρ x) t).imp (swept_ray m n) (p.inside_ray m n)

theorem meet (q : Model g) :
    trace ρ g ∩ (g ∘ shrink ρ) '' box = (g ∘ shrink ρ) '' cube := by
  obtain ⟨f,l⟩ := p.between q
  refine Subset.antisymm ?_ (subset_inter l.right (image_mono cube_box))
  rintro _ ⟨⟨⟨x,s⟩,⟨m,n⟩,rfl⟩,y,v,h⟩
  obtain ⟨z,a,t,b,rfl⟩ := coordinates v
  have e := q.inj (p.maps v) (p.run_maps (show (x,s) ∈ cube ×ˢ times from ⟨m,n⟩)) h
  rw [rays a b.1,run] at e
  have u : 0 < rate ρ x s := (p.pos _).trans_le (p.rate_bounds x n).1
  have r := congrArg norm e
  change ‖(ρ z*t) • z‖ = ‖rate ρ x s • x‖ at r
  rw [ray a (mul_nonneg (p.pos _).le b.1),ray m u.le] at r
  have j := (ray_eq a m (r.symm ▸ u) u e).1
  subst z
  have w := le_antisymm (r.symm.trans_le (mul_le_of_le_one_right (p.pos x).le b.2))
    (p.rate_bounds x n).1
  exact ⟨x,m,by simp [run,w,cube_eq m]⟩

end Radius
end
end Tame.Matching
end

/-! ## Intrexagon.MatchThin -/
section

/-! # Controlling the image ball by the diameter of its marked interval -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r ε δ : ℝ}
  {A B I O L P : Set Sphere} {M : Set R3} {d e : Plane → R3} {w g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {ρ : R3 → ℝ} {C : Set R3}

def Thin (ε : ℝ) (g : R3 → Sphere) :=
  ∀ t ∈ spanI, ∀ s ∈ spanI, dist (g (ax t)) (g (ax s)) < ε / 3

theorem thin_width (p : Model g) (v : 0 < ε) (t : Thin ε g) :
    ∃ r > 0, ∀ ρ C, Radius ρ C r → Tiny ε ((g ∘ shrink ρ) '' box) := by
  obtain ⟨δ,q,k⟩ := Metric.uniformContinuousOn_iff.mp
    (box_compact.uniformContinuousOn_of_continuous p.cont) (ε/3) (by positivity)
  refine ⟨δ/2,half_pos q,fun ρ C h => ?_⟩
  have a {x} (m : x ∈ box) : (shrink ρ x).1 ∈ spanI := (box_iff.mp (h.maps m)).1
  have b {x} (m : x ∈ box) :
      dist (g (shrink ρ x)) (g (ax (shrink ρ x).1)) < ε/3 := by
    refine k _ (h.maps m) _ (ax_mem (a m)) ?_
    simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,ax,
      sub_self,sub_zero,norm_zero]
    exact max_lt q ((h.thin m).trans_lt (half_lt_self q))
  rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩
  have l := dist_triangle (g (shrink ρ x)) (g (ax (shrink ρ x).1)) (g (shrink ρ y))
  have r := dist_triangle_right (g (ax (shrink ρ x).1)) (g (shrink ρ y)) (g (ax (shrink ρ y).1))
  simp only [comp_apply]
  linarith [b i,b j,t _ (a i) _ (a j)]

abbrev read (g : R3 → Sphere) (h : Sphere → Sphere) := invFunOn g cube ∘ h

theorem Frame.reads (p : Frame K H S I O a b g h) : Fit (read g h) (surface S) cube :=
  ((on_boundary p.model).inverse cube_compact).comp p.border

theorem Frame.decode (p : Frame K H S I O a b g h) {x} (i : x ∈ surface S) :
    g (read g h x) = h x := (on_boundary p.model).right (p.border.maps i)

theorem Frame.minus (p : Frame K H S I O a b g h) : read g h (onK K a) = ax (-1) := by
  rw [read,comp_apply,p.left]
  exact (on_boundary p.model).left Matching.minus

theorem Frame.plus (p : Frame K H S I O a b g h) : read g h (onK K b) = ax 1 := by
  rw [read,comp_apply,p.right]
  exact (on_boundary p.model).left Matching.plus

theorem Frame.near (p : Frame K H S I O a b g h) (i : 0 < r)
    {x} (m : x ∈ surface S) (v : (read g h x).2 = 0) :
    ∃ A ∈ 𝓝 x, ∀ y ∈ A ∩ surface S, ‖(read g h y).2‖ ≤ r := by
  have j := p.reads.cont.snd.norm x m
  have u : ‖(read g h x).2‖ < r := by rw [v,norm_zero]; exact i
  obtain ⟨A,q,l⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (j (gt_mem_nhds u))
  exact ⟨A,q,fun _ h => le_of_lt (l h)⟩

theorem endpoints (q : Trim K J S I O L P a b d e M) :
    onK K a ∈ caps J d e ∧ onK K b ∈ caps J d e :=
  ⟨q.both.subset ⟨q.old.first,q.small.first⟩,q.both.subset ⟨q.old.last,q.small.last⟩⟩

theorem Frame.slim (p : Frame K H S I O a b g h) (c : ∀ t, View.BoxAt K t)
    (v : 0 < ε) (s : Short K a b ε) (l : Thin ε g) :
    ∃ J L P d e M, Trim K J S I O L P a b d e M ∧ Tiny ε (closure L) ∧
      ∃ ρ r, Radius ρ (read g h '' caps J d e) r ∧ Tiny ε ((g ∘ shrink ρ) '' box) := by
  obtain ⟨r,a₀,u⟩ := thin_width p.model v l
  obtain ⟨A,i,m⟩ := p.near a₀ p.cell.first (by rw [p.minus]; rfl)
  obtain ⟨B,j,n⟩ := p.near a₀ p.cell.last (by rw [p.plus]; rfl)
  obtain ⟨x,w,t,u₀,t₀,t₁,y,z,b⟩ := s
  obtain ⟨J,L,P,d,e,M,q,_,_,z₁,z₂,g₀⟩ :=
    p.cell.trim_fixed c (View.links_fence p.cell.links) isOpen_ball z i j
  have k : IsClosed (caps J d e) := (pane_closed J q.cut.new.left).union (pane_closed J q.cut.new.right)
  have a := (k.isCompact.image_of_continuousOn (p.reads.cont.mono q.on_surface)).isClosed
  obtain ⟨ρ,D⟩ := radius a₀ a ⟨_,(endpoints q).1,p.minus⟩ ⟨_,(endpoints q).2,p.plus⟩ (by
    rintro _ ⟨y,h,rfl⟩
    exact h.elim (fun t => m _ ⟨z₁ t,q.on_surface h⟩) (fun t => n _ ⟨z₂ t,q.on_surface h⟩))
  exact ⟨J,L,P,d,e,M,q,Short.tiny q u₀ t₀ t₁ y g₀ b,ρ,r,D,u ρ _ D⟩

end
end Tame.Matching
end

/-! ## Intrexagon.MatchAssembly -/
section

/-! # A finite assembly of active balls and fixed regions
The two marked sets need only visit corresponding balls. Only the
intersection of adjacent domains has to be fixed at the next step.
A fixed region contributes one singleton cell for each of its points. -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u : ℝ} {X Y I O : Set Sphere}
  {d e f : Plane → R3} {g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {C U Z X₁ X₂ Y₁ Y₂ Z₁ Z₂ C₁ C₂ D₁ D₂ : Set Sphere}
variable {ℬ ℬ₁ ℬ₂ : Set (Set Sphere)}

theorem Frame.congr (p : Frame K H S I O a b g h) (e : EqOn h j (closure I)) :
    Frame K H S I O a b g j := by
  have f := e.mono p.cell.split.left.limit
  exact ⟨p.cell,p.model,p.total.congr e,p.border.congr f,
    (f p.cell.first).symm.trans p.left,(f p.cell.last).symm.trans p.right⟩

inductive Assembly (K : Knot) : Set Sphere → Set Sphere → Set Sphere → Set Sphere →
    Set Sphere → (Sphere → Sphere) → Set (Set Sphere) → Prop where
  | active {H S I O a b g h : _} (p : Frame K H S I O a b g h) :
      Assembly K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I}
  | frozen {X Y h : _} (c : IsClosed X) (p : Fit h X Y) : Assembly K X Y ∅ ∅ X h ((fun x => {x}) '' X)
  | join {X₁ Y₁ C₁ D₁ Z₁ X₂ Y₂ C₂ D₂ Z₂ h ℬ₁ ℬ₂ Z : _}
      (p : Assembly K X₁ Y₁ C₁ D₁ Z₁ h ℬ₁)
      (q : Assembly K X₂ Y₂ C₂ D₂ Z₂ h ℬ₂)
      (m : Fit h (X₁ ∪ X₂) (Y₁ ∪ Y₂)) (i : X₁ ∩ X₂ ⊆ Z₁ ∩ Z₂)
      (z : Z ⊆ Z₁ ∪ Z₂) :
      Assembly K (X₁ ∪ X₂) (Y₁ ∪ Y₂) (C₁ ∪ C₂) (D₁ ∪ D₂) Z h (ℬ₁ ∪ ℬ₂)

namespace Assembly

theorem fit (s : Assembly K X Y C D Z h ℬ) : Fit h X Y := by
  cases s with
  | active p => exact p.total
  | frozen _ p => exact p
  | join _ _ m _ _ => exact m

theorem closed (s : Assembly K X Y C D Z h ℬ) : IsClosed X := by
  induction s with
  | active => exact isClosed_closure
  | frozen c => exact c
  | join _ _ _ _ _ a b => exact a.union b

theorem fixed (s : Assembly K X Y C D Z h ℬ) : Z ⊆ X := by
  induction s with
  | active p => exact p.cell.split.left.limit
  | frozen => exact Subset.rfl
  | join _ _ _ _ z a b => exact z.trans (union_subset_union a b)

theorem cover (s : Assembly K X Y C D Z h ℬ) : ⋃₀ ℬ = X := by
  induction s with
  | active => exact sUnion_singleton _
  | frozen => ext; simp
  | join _ _ _ _ _ a b => rw [sUnion_union,a,b]

theorem sub (s : Assembly K X Y C D Z h ℬ) (U) (i : U ∈ ℬ) : U ⊆ X :=
  (subset_sUnion_of_mem i).trans s.cover.subset

theorem congr (s : Assembly K X Y C D Z h ℬ) (e : EqOn h j X) : Assembly K X Y C D Z j ℬ := by
  induction s with
  | active p => exact active (p.congr e)
  | frozen c p => exact frozen c (p.congr e)
  | join _ _ m i z a b =>
    exact join (a (e.mono subset_union_left)) (b (e.mono subset_union_right)) (m.congr e) i z

theorem visits (s : Assembly K X Y C D Z h ℬ) :
    (∀ x ∈ C, ∃ U ∈ ℬ, x ∈ U ∧ (D ∩ h '' U).Nonempty) ∧
    (∀ y ∈ D, ∃ U ∈ ℬ, y ∈ h '' U ∧ (C ∩ U).Nonempty) := by
  induction s with
  | @active H S I O a b g h p =>
    have i : onK K a ∈ arc K a b := mem_image_of_mem _ (left_mem_Icc.mpr p.cell.lt.le)
    have j : g (ax (-1)) ∈ g '' axis :=
      mem_image_of_mem _ (mem_image_of_mem _ (by norm_num [spanI]))
    have c := p.cell.closed_arc.image_subset
    have d : g '' axis ⊆ h '' closure I := by
      rw [p.total.image]
      exact image_mono axis_sub
    exact ⟨fun _ m => ⟨_,rfl,c m,_,j,d j⟩,fun _ m => ⟨_,rfl,d m,_,i,c i⟩⟩
  | frozen => simp
  | join _ _ _ _ _ a b =>
    constructor
    · rintro x (i|i)
      · obtain ⟨U,u,m,y,j,k⟩ := a.1 x i
        exact ⟨U,Or.inl u,m,y,Or.inl j,k⟩
      obtain ⟨U,u,m,y,j,k⟩ := b.1 x i
      exact ⟨U,Or.inr u,m,y,Or.inr j,k⟩
    rintro y (i|i)
    · obtain ⟨U,u,m,x,j,k⟩ := a.2 y i
      exact ⟨U,Or.inl u,m,x,Or.inl j,k⟩
    obtain ⟨U,u,m,x,j,k⟩ := b.2 y i
    exact ⟨U,Or.inr u,m,x,Or.inr j,k⟩

end Assembly
end
end Tame.Matching
end

/-! ## Intrexagon.MatchChange -/
section

/-! # Refining two assemblies with a common fixed seam -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {a b u v r ε : ℝ} {X Y : Set Sphere} {e f : Plane → R3} {g : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {C U V Z X₁ X₂ Y₁ Y₂ Z₁ Z₂ C₁ C₂ D₁ D₂ : Set Sphere}
variable {𝒜 ℬ ℬ₁ ℬ₂ : Set (Set Sphere)} {j₁ j₂ : Sphere → Sphere}

def Fine (h : Sphere → Sphere) (ℬ : Set (Set Sphere)) (ε : ℝ) :=
  ∀ U ∈ ℬ, Tiny ε U ∧ Tiny ε (h '' U)

theorem Fine.points (h : Sphere → Sphere) (X : Set Sphere) (v : 0 < ε) :
    Fine h ((fun x => {x}) '' X) ε := by
  rintro _ ⟨x,_,rfl⟩
  simp [Tiny,v]

structure Change (Z : Set Sphere) (h : Sphere → Sphere) (𝒜 : Set (Set Sphere))
    (ε : ℝ) (j : Sphere → Sphere) (ℬ : Set (Set Sphere)) : Prop where
  keep : EqOn j h Z
  small : Fine j ℬ ε
  sub : ∀ U ∈ ℬ, ∃ V ∈ 𝒜, U ⊆ V ∧ j '' U ⊆ h '' V

def Refine (K : Knot) (X Y C D Z : Set Sphere) (h : Sphere → Sphere)
    (ℬ : Set (Set Sphere)) (ε : ℝ) :=
  ∃ j 𝒜, Assembly K X Y C D Z j 𝒜 ∧ Change Z h ℬ ε j 𝒜

theorem refine_one (p : Fit h X Y) (q : Assembly K X Y C D Z j 𝒜)
    (e : EqOn j h Z) (f : Fine j 𝒜 ε) : Refine K X Y C D Z h {X} ε := by
  have m : MapsTo j X (h '' X) := p.image.symm ▸ q.fit.maps
  exact ⟨j,𝒜,q,e,f,
    fun _ u => ⟨_,rfl,q.sub _ u,image_subset_iff.mpr (m.mono_left (q.sub _ u))⟩⟩

theorem Change.congr (p : Change Z h 𝒜 ε j ℬ)
    (q : Assembly K X Y C D Z j ℬ) (e : EqOn j j₁ X) : Change Z h 𝒜 ε j₁ ℬ := by
  refine ⟨(e.mono q.fixed).symm.trans p.keep,?_,?_⟩
  · intro U i
    rw [← (e.mono (q.sub _ i)).image_eq]
    exact p.small _ i
  intro U i
  rw [← (e.mono (q.sub _ i)).image_eq]
  exact p.sub _ i

theorem Change.join {𝒜₁ 𝒜₂ : Set (Set Sphere)}
    (p : Change Z₁ h 𝒜₁ ε j ℬ₁) (q : Change Z₂ h 𝒜₂ ε j ℬ₂)
    (z : Z ⊆ Z₁ ∪ Z₂) : Change Z h (𝒜₁ ∪ 𝒜₂) ε j (ℬ₁ ∪ ℬ₂) := by
  refine ⟨(p.keep.union q.keep).mono z,?_,?_⟩
  · exact fun U i => i.elim (p.small U) (q.small U)
  rintro U (i|i)
  · obtain ⟨V,v,a,b⟩ := p.sub U i
    exact ⟨V,Or.inl v,a,b⟩
  obtain ⟨V,v,a,b⟩ := q.sub U i
  exact ⟨V,Or.inr v,a,b⟩

theorem Refine.join (p : Assembly K X₁ Y₁ C₁ D₁ Z₁ h ℬ₁)
    (q : Assembly K X₂ Y₂ C₂ D₂ Z₂ h ℬ₂)
    (m : Fit h (X₁ ∪ X₂) (Y₁ ∪ Y₂)) (i : X₁ ∩ X₂ ⊆ Z₁ ∩ Z₂)
    (z : Z ⊆ Z₁ ∪ Z₂) (r : Refine K X₁ Y₁ C₁ D₁ Z₁ h ℬ₁ ε)
    (s : Refine K X₂ Y₂ C₂ D₂ Z₂ h ℬ₂ ε) :
    Refine K (X₁ ∪ X₂) (Y₁ ∪ Y₂) (C₁ ∪ C₂) (D₁ ∪ D₂) Z h (ℬ₁ ∪ ℬ₂) ε := by
  obtain ⟨j₁,𝒜₁,a,u⟩ := r
  obtain ⟨j₂,𝒜₂,b,v⟩ := s
  have o : EqOn j₁ h (X₁ ∩ X₂) := u.keep.mono (i.trans inter_subset_left)
  have o' : EqOn j₂ h (X₁ ∩ X₂) := v.keep.mono (i.trans inter_subset_right)
  have meet : Y₁ ∩ Y₂ ⊆ j₁ '' (X₁ ∩ X₂) := by
    rw [o.image_eq,m.inj.image_inter subset_union_left subset_union_right,p.fit.image,q.fit.image]
  obtain ⟨j,c,e,f⟩ := a.fit.glue b.fit a.closed b.closed (o.trans o'.symm) meet
  exact ⟨j,_,(a.congr e.symm).join (b.congr f.symm) c i z,
    (u.congr a e.symm).join (v.congr b f.symm) z⟩

end
end Tame.Matching
end

/-! ## Intrexagon.MatchTrim -/
section

/-! # Extending over the discarded layer and matching the smaller ball -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T : Set Space} {a b u v t l r ε : ℝ}
  {X Y A B I O L P : Set Sphere} {M : Set R3} {d e : Plane → R3} {w g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {ρ : R3 → ℝ}

theorem Frame.trim (p : Frame K H S I O a b g h) (c : ∀ t, View.BoxAt K t)
    (n : ¬ Minor.HasCertificate K) (v : 0 < ε) (s : Short K a b ε) (l : Thin ε g) :
    Refine K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I} ε := by
  obtain ⟨J,L,P,d,e,M,q,a₀,ρ,r,D,b₀⟩ := p.slim c v s l
  let k := g ∘ shrink ρ
  have i := D.model p.model
  obtain ⟨F,u⟩ := D.between p.model
  have common (x) (j : x ∈ surface S) : x ∈ caps J d e ↔ h x ∈ k '' cube := by
    rw [← p.decode j]
    exact (p.reads.inj.mem_image_iff q.on_surface j).symm.trans
      (D.surface p.model (p.reads.maps j)).symm
  obtain ⟨R,s₀,solid⟩ := q.solid
  obtain ⟨E,F',flat⟩ := q.affine solid
  obtain ⟨w,wind⟩ := q.winding solid
  obtain ⟨m,⟨disk⟩⟩ := flat.disk wind (flat.lining q solid) n
  obtain ⟨G,y,bg,z⟩ := q.prescribed solid flat disk u p.border common
  obtain ⟨j,w,t⟩ := fill_ball q.small i z
  let X := closure I \ L
  have xc : IsClosed X := isClosed_closure.sdiff q.small.split.left.opened
  have xo : surface S ⊆ X :=
    fun _ m => ⟨p.cell.split.left.limit m,fun a => disjoint_left.mp p.cell.split.miss (q.sub a) m⟩
  have xx : X ∪ closure L = closure I := by
    refine Subset.antisymm (union_subset sdiff_subset (closure_mono q.sub)) ?_
    exact fun _ m => or_iff_not_imp_right.mpr fun h => ⟨m,fun k => h (subset_closure k)⟩
  have xy : X ∩ closure L = surface (reduced J d e M) := by
    refine Subset.antisymm (fun _ m => (q.small.split.left.edge.subset m.2).resolve_left m.1.2) ?_
    exact fun _ m => ⟨⟨closure_mono q.sub (q.small.split.left.limit m),
      disjoint_right.mp q.small.split.miss m⟩,q.small.split.left.limit m⟩
  obtain ⟨B,A,o,h'⟩ := y.glue w xc isClosed_closure (xy.symm ▸ t.symm)
    (by rw [D.meet p.model,xy,z.image])
  have keep : EqOn B h (surface S) := (o.mono xo).trans bg
  have border := z.congr (t.symm.trans (h'.mono q.small.split.left.limit).symm)
  change Fit B (X ∪ closure L) (trace ρ g ∪ k '' box) at A
  have c' : trace ρ g ∪ k '' box = g '' box := D.cover g
  rw [xx,c'] at A
  have eq (x) : k (ax x) = g (ax x) := congrArg g (D.axis_eq x)
  have newF : Frame K J (reduced J d e M) L P a b k B :=
    ⟨q.small,i,w.congr h'.symm,border,(keep p.cell.first).trans (p.left.trans (eq _).symm),
      (keep p.cell.last).trans (p.right.trans (eq _).symm)⟩
  have step : k '' axis = g '' axis := by
    rw [axis,image_image,image_image]
    exact image_congr fun x _ => eq x
  have joined := (Assembly.frozen (K:=K) xc (y.congr o.symm)).join (Assembly.active newF)
    (by rw [xx,c']; exact A) (fun _ m => ⟨m.1,xy.subset m⟩) (xo.trans subset_union_left)
  rw [xx,c',empty_union,empty_union,step] at joined
  apply refine_one p.total joined keep
  rintro U (m|m)
  · exact Fine.points B X v U m
  rw [mem_singleton_iff] at m
  subst U
  rw [newF.total.image]
  exact ⟨a₀,b₀⟩

end
end Tame.Matching
end

/-! ## Intrexagon.MatchMesh -/
section

/-! # A finite depth for simultaneous shrinking
The source parameter widths decrease by a factor at most 3/4. The
target diameters are read on successive halves of a fixed interval. -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r ε δ : ℝ}
  {X Y I O L R P Q : Set Sphere} {d e f : Plane → R3} {g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
variable {S₁ S₂ : Set Space} {g₁ g₂ : R3 → Sphere}
attribute [local instance] Double.metric
variable {C Z : Set Sphere}
variable {ℬ : Set (Set Sphere)}

def Ready (K : Knot) (a b ε : ℝ) (n : ℕ) :=
  ∀ u v, a ≤ u → u < v → v ≤ b → v-u ≤ (3/4:ℝ)^n * (b-a) → Short K u v ε

def Close (g : R3 → Sphere) (ε : ℝ) (n : ℕ) :=
  ∀ s ∈ spanI, ∀ t ∈ spanI, |s-t| ≤ (1/2:ℝ)^n * 2 → dist (g (ax s)) (g (ax t)) < ε/3

variable {n : ℕ}
theorem Ready.part (p : Ready K a b ε (n+1)) (l : a ≤ u) (r : v ≤ b)
    (m : v-u ≤ 3/4*(b-a)) : Ready K u v ε n := by
  intro x y i j k h
  apply p x y (l.trans i) j (k.trans r)
  rw [pow_succ,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left m (by positivity))

theorem Close.part (p : Close g ε (n+1)) (l : r ∈ spanI)
    (q : ∀ t, k (ax t) = g (ax ((t+r)/2))) : Close k ε n := by
  have m (s) (i : s ∈ spanI) : (s+r)/2 ∈ spanI := by
    constructor <;> linarith [i.1,i.2,l.1,l.2]
  intro s i t j h
  rw [q,q]
  apply p _ (m s i) _ (m t j)
  rw [show (s+r)/2-(t+r)/2 = (s-t)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    pow_succ]
  linarith

theorem ready_close (K : Knot) (a b : ℝ) (p : Model g) (v : 0 < ε) :
    ∃ n, Ready K a b ε n ∧ Close g ε n := by
  obtain ⟨δ,d,h⟩ := short_range K a b v
  have c : ContinuousOn (g ∘ ax) spanI :=
    p.cont.comp (by unfold ax; fun_prop) (fun _ i => ax_mem i)
  obtain ⟨r,t,j⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) (ε/3) (by positivity)
  have l : Tendsto (fun n : ℕ => (3/4:ℝ)^n * (b-a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const (b-a)
  have u : Tendsto (fun n : ℕ => (1/2:ℝ)^n * 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2:ℝ)
  obtain ⟨n,f,k⟩ := ((l.eventually (gt_mem_nhds d)).and (u.eventually (gt_mem_nhds t))).exists
  refine ⟨n,fun x y i e z m => h x y i e z (m.trans_lt f),?_⟩
  intro x i y e m
  exact j _ i _ e (by rw [Real.dist_eq]; exact m.trans_lt k)

theorem Frame.depth (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) (v : 0 < ε)
    (p : Frame K H S I O a b g h) (s : Ready K a b ε n) (l : Close g ε n) :
    Refine K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I} ε := by
  induction n generalizing H S I O a b g h with
  | zero =>
    have r := s a b le_rfl p.cell.lt le_rfl (by simp)
    have u : Thin ε g := by
      intro x i y j
      apply l _ i _ j
      rw [abs_le,pow_zero,one_mul]
      constructor <;> linarith [i.1,i.2,j.1,j.2]
    exact p.trim c no v r u
  | succ n ih =>
    obtain ⟨J,S₁,S₂,L,R,P,Q,t,w,d⟩ := divide p.cell c
    obtain ⟨G,j,left,right,total,keep,axis_eq⟩ := d.frames p
    have r := ih left (s.part le_rfl d.right.lt.le d.bound₁)
      (l.part (r:=-1) (by norm_num [spanI]) (by
        intro x
        rw [← sub_eq_add_neg]
        exact axis_eq _))
    have q := ih right (s.part d.left.lt.le le_rfl d.bound₂)
      (l.part (r:=1) (by norm_num [spanI]) (by
        intro x
        rw [comp_apply,show (hi ∘ rev) (ax x) = ax ((x+1)/2) by
          refine Prod.ext ?_ rfl; dsimp [hi,rev,ax]; ring,axis_eq]))
    have target : (G ∘ lo) '' box ∪ (G ∘ hi ∘ rev) '' box = g '' box := by
      rw [← left.total.image,← right.total.image,← image_union,d.cover,total.image]
    have marked : (G ∘ lo) '' axis ∪ (G ∘ hi ∘ rev) '' axis = g '' axis := by
      rw [image_comp,image_comp,image_comp,rev_axis,←image_union,cover_axis,axis,image_image,image_image]
      exact image_congr fun _ _ => axis_eq _
    have joined := Refine.join (.active left) (.active right)
      (by rw [d.cover,target]; exact total) d.seam d.old r q
    have cover : arc K a t ∪ arc K t b = arc K a b := by
      rw [arc,arc,← image_union,Icc_union_Icc_eq_Icc d.left.lt.le d.right.lt.le]
    rw [d.cover,target,marked,cover] at joined
    obtain ⟨f,ℬ,z,v⟩ := joined
    exact refine_one p.total z (v.keep.trans keep) v.small

theorem Frame.refine (p : Frame K H S I O a b g h)
    (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) (v : 0 < ε) :
    Refine K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I} ε := by
  obtain ⟨n,s,l⟩ := ready_close K a b p.model v
  exact p.depth c no v s l

theorem Assembly.refine (p : Assembly K X Y C D Z h ℬ)
    (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) (v : 0 < ε) :
    Refine K X Y C D Z h ℬ ε := by
  induction p with
  | active p => exact p.refine c no v
  | frozen u p =>
    exact ⟨_,_,.frozen u p,(fun _ _ => rfl),Fine.points _ _ v,fun _ m => ⟨_,m,Subset.rfl,Subset.rfl⟩⟩
  | join p q m i z a b => exact Refine.join p q m i z a b

end
end Tame.Matching
end

/-! ## Intrexagon.MatchSequence -/
section

/-! # Iterating simultaneous refinements in the compact double -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {a b u v t l r ε δ : ℝ} {X B : Set Sphere}
  {f : Plane → R3} {w : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {C F U V W Z : Set Sphere}
variable {𝒜 ℬ 𝒞 : Set (Set Sphere)} {j₁ : Sphere → Sphere}

theorem Change.trans (p : Change Z h 𝒜 ε j ℬ) (q : Change Z j ℬ δ j₁ 𝒞) :
    Change Z h 𝒜 δ j₁ 𝒞 := by
  refine ⟨q.keep.trans p.keep,q.small,?_⟩
  intro U i
  obtain ⟨V,v,l,r⟩ := q.sub _ i
  obtain ⟨W,w,a,b⟩ := p.sub _ v
  exact ⟨W,w,l.trans a,r.trans b⟩

structure Stage (K : Knot) (C D Z : Set Sphere) where
  map : Sphere → Sphere
  balls : Set (Set Sphere)
  assembled : Assembly K univ univ C D Z map balls

namespace Stage

def homeo (s : Stage K C D Z) : Sphere ≃ₜ Sphere :=
  let bij : Bijective s.map := ⟨fun _ _ => s.assembled.fit.inj (mem_univ _) (mem_univ _),
    fun y => (s.assembled.fit.onto (mem_univ y)).imp fun _ h => h.2⟩
  have c : Continuous (Equiv.ofBijective s.map bij) := continuousOn_univ.mp s.assembled.fit.cont
  c.homeoOfEquivCompactToT2

theorem next (s : Stage K C D Z) (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K)
    (v : 0 < ε) : ∃ r : Stage K C D Z, Change Z s.map s.balls ε r.map r.balls := by
  obtain ⟨j,ℬ,p,q⟩ := s.assembled.refine c no v
  exact ⟨⟨j,ℬ,p⟩,q⟩

theorem sequence (s : Stage K C D Z) (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) :
    ∃ H B, Cells.Shrinking C D H B ∧ ∀ n, EqOn (H n) s.map Z := by
  have step (n : ℕ) (r : Stage K C D Z) :=
    r.next c no (show 0 < (1/2:ℝ)^(n+1) by positivity)
  choose F f using step
  let U : ℕ → Stage K C D Z := Nat.rec s F
  have succ (n : ℕ) : Change Z (U n).map (U n).balls ((1/2:ℝ)^(n+1))
      (U (n+1)).map (U (n+1)).balls := f n (U n)
  have later (n m : ℕ) (l : n < m) :
      Change Z (U n).map (U n).balls ((1/2:ℝ)^m) (U m).map (U m).balls := by
    induction m, l using Nat.le_induction with
    | base => exact succ _
    | succ m _ ih => exact ih.trans (succ m)
  refine ⟨fun n => (U n).homeo,fun n => (U n).balls,
    ⟨fun n => (U n).assembled.visits,?_,?_⟩,?_⟩
  · intro n m i x
    rcases i.eq_or_lt with rfl|l
    · exact Or.inl rfl
    obtain ⟨U,u,b⟩ := mem_sUnion.mp ((U m).assembled.cover.symm.subset (mem_univ x))
    obtain ⟨V,v,i,j⟩ := (later _ _ l).sub U u
    exact Or.inr ⟨V,v,i b,j (mem_image_of_mem _ b)⟩
  · intro ε p
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    filter_upwards [u.eventually (gt_mem_nhds p),eventually_gt_atTop 0] with n i j
    intro V v x a y b
    have q := (later 0 n j).small V v
    exact ⟨(q.1 x a y b).trans i,(q.2 _ (mem_image_of_mem _ a) _ (mem_image_of_mem _ b)).trans i⟩
  rintro (_|n)
  · exact fun _ _ => rfl
  exact (later 0 _ (Nat.succ_pos n)).keep

end Stage
end
end Tame.Matching
end

/-! ## Intrexagon.MatchCircle -/
section

/-! # The compactified axis as an ambient round circle -/
noncomputable def Tame.Double.circle : Set Tame.Double.Sphere := OnePoint.some '' Tame.roundCircle

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {b u : ℝ} {d e : Plane → R3} {j : Sphere → Sphere} {y : R3} {z : Plane}
open Tame.Cut
attribute [local instance] Double.metric
open WeakSakuma.Puncture

def north : Space := !₂[0,1,0]

theorem on_round (p : Space) : p ∈ Tame.roundCircle ↔ p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0 := by
  rw [← toR3.injective.mem_set_image,toR3_round]
  rfl

theorem swap_round (p : Space) :
    Puncture.swap north p ∈ Double.circle ↔ p 1 = 1/2 ∧ p 2 = 0 := by
  by_cases e : p = north
  · rw [e,swap_self]
    norm_num [Double.circle,north]
  rw [swap_of_ne e,Double.circle,OnePoint.coe_injective.mem_set_image,on_round]
  -- On the equatorial plane the circle equation is linear in the squared distance to north.
  have via_dist (y : Space) (z : y 2 = 0) :
      y 0 ^ 2 + y 1 ^ 2 = 1 ↔ dist y north ^ 2 = 2 * -(y 1 - 1) := by
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    change _ ↔ ‖y 0 - 0‖ ^ 2 + ‖y 1 - 1‖ ^ 2 + ‖y 2 - 0‖ ^ 2 = _
    simp only [z,sub_zero,Real.norm_eq_abs,sq_abs]
    rw [sub_sq,mul_one,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      ← add_assoc,← add_sub_assoc,sub_add_eq_add_sub,neg_sub,mul_sub,mul_one,sub_left_inj,
      show (2:ℝ) = 1 + 1 by norm_num,add_left_inj]
  have a : dist p north ≠ 0 := dist_ne_zero.mpr e
  have z : invAt north p 2 = 0 ↔ p 2 = 0 := by
    change (dist p north)⁻¹ ^ 2 * (p 2 - 0) + 0 = 0 ↔ _
    simp [a]
  rw [← z]
  apply and_congr_left
  intro h
  rw [via_dist _ h,dist_invAt]
  change (dist p north)⁻¹ ^ 2 = 2 * -((dist p north)⁻¹ ^ 2 * (p 1 - 1) + 1 - 1) ↔ _
  have nz := pow_ne_zero 2 (inv_ne_zero a)
  rw [add_sub_cancel_right,← mul_neg,mul_left_comm,left_eq_mul₀ nz]
  rw [neg_sub,mul_comm,← eq_div_iff (two_ne_zero : (2:ℝ) ≠ 0),sub_eq_iff_eq_add]
  nth_rw 1 [← add_halves (1:ℝ)]
  rw [add_right_inj,eq_comm]

def line : Set World := insert ∞ (range (fun s => (↑(ax s) : World)))

def unwrap : World ≃ₜ Sphere :=
  ((Homeomorph.addRight (0,(1/2:ℝ),0)).trans toR3.symm).onePointCongr.trans (involution north)

theorem line_round : unwrap '' line = Double.circle := by
  have m : unwrap ⁻¹' Double.circle = line := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      change (↑north : Sphere) ∈ Double.circle ↔ ∞ ∈ line
      simp [line,Double.circle,on_round,north]
    | coe y =>
      change Puncture.swap north (toR3.symm (y + (0,1/2,0))) ∈ Double.circle ↔ (↑y : World) ∈ line
      rw [swap_round]
      change y.2.1 + 1/2 = 1/2 ∧ y.2.2 + 0 = 0 ↔ _
      simp only [add_eq_right,add_zero,line,mem_insert_iff,OnePoint.coe_ne_infty,false_or,
        mem_range,OnePoint.coe_injective.eq_iff]
      constructor
      · rintro ⟨i,j⟩
        exact ⟨y.1,Prod.ext rfl (Prod.ext i.symm j.symm)⟩
      rintro ⟨s,rfl⟩
      exact ⟨rfl,rfl⟩
  rw [← m,image_preimage_eq _ unwrap.surjective]

end
end Tame.Matching
end

/-! ## Intrexagon.MatchAxis -/
section

/-! # Two ball models with opposite orientations on the shared poles -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a u l : ℝ} {e : Plane → R3} {h j : Sphere → Sphere} {x y : R3}
open Tame.Cut
attribute [local instance] Double.metric
open WeakSakuma.Puncture

abbrev incl : R3 → World := OnePoint.some
abbrev flip : World ≃ₜ World := involution 0

theorem flip_twice (x) : flip (flip x) = x := swap_twice _ _

theorem flip_line : MapsTo flip line line := by
  rintro _ (rfl | ⟨s,rfl⟩)
  · exact Or.inr ⟨0,rfl⟩
  change Puncture.swap (0:R3) (ax s) ∈ line
  by_cases h : ax s = 0
  · rw [h,swap_self]
    exact Or.inl rfl
  rw [swap_of_ne h,invAt,sub_zero,add_zero]
  refine Or.inr ⟨(dist (ax s) 0)⁻¹ ^ 2 * s,congrArg OnePoint.some ?_⟩
  simp [ax,Prod.smul_mk]

theorem line_part : line ∩ closure base = incl '' axis := by
  rw [base,compact_ball _ zero_lt_one]
  apply Subset.antisymm
  · rintro _ ⟨l,x,m,rfl⟩
    rcases l with h|⟨s,h⟩
    · exact (OnePoint.coe_ne_infty _ h).elim
    have e := OnePoint.coe_injective h
    subst x
    exact ⟨_,⟨s,(box_iff.mp m).1,rfl⟩,rfl⟩
  rintro _ ⟨x,m,rfl⟩
  refine ⟨?_,x,axis_sub m,rfl⟩
  obtain ⟨s,_,rfl⟩ := m
  exact Or.inr ⟨s,rfl⟩

theorem flipped : flip '' closure base = closure (farAt (0:R3) 1) := by
  rw [flip,base,Homeomorph.image_closure,inversion_swaps]

theorem whole_line : incl '' axis ∪ flip '' (incl '' axis) = line := by
  rw [← line_part]
  apply Subset.antisymm
  · exact union_subset inter_subset_left (flip_line.mono_left inter_subset_left).image_subset
  intro x m
  rcases (model (0:R3)).full.symm.subset (mem_univ x) with i|i
  · exact Or.inl ⟨m,i⟩
  obtain ⟨y,j,rfl⟩ := flipped.symm.subset i
  exact Or.inr ⟨y,⟨flip_twice y ▸ flip_line m,j⟩,rfl⟩

abbrev firstModel := unwrap ∘ incl
abbrev lastModel := unwrap ∘ flip ∘ incl ∘ rev

theorem first_model : Model firstModel := Fit.inclusion
  (unwrap.continuous.comp OnePoint.continuous_coe).continuousOn
  (unwrap.injective.comp OnePoint.coe_injective).injOn

theorem last_model : Model lastModel := Fit.inclusion
  (unwrap.continuous.comp (flip.continuous.comp (OnePoint.continuous_coe.comp rev_cont))).continuousOn
  (unwrap.injective.comp (flip.injective.comp
    (OnePoint.coe_injective.comp (show Involutive rev from rev_rev).injective))).injOn

theorem first_box : firstModel '' box = unwrap '' closure base := by
  rw [firstModel,image_comp,base,compact_ball _ zero_lt_one]

theorem last_box : lastModel '' box = unwrap '' closure (farAt (0:R3) 1) := by
  rw [lastModel,image_comp,image_comp,image_comp,rev_box.image,← flipped,base,
    compact_ball _ zero_lt_one]

theorem models_cover : firstModel '' box ∪ lastModel '' box = univ := by
  rw [first_box,last_box,← image_union,(model (0:R3)).full,image_univ,unwrap.surjective.range_eq]

theorem models_meet : firstModel '' box ∩ lastModel '' box = firstModel '' cube := by
  rw [first_box,last_box,← image_inter unwrap.injective,(model (0:R3)).inter,
    firstModel,image_comp]

theorem models_seam : lastModel '' cube = firstModel '' cube := by
  rw [lastModel,image_comp,image_comp,image_comp,rev_cube.image,firstModel,image_comp,
    show incl '' cube = rimAt (0:R3) 1 from rfl,flip,(inversion_fixes _).image_eq,image_id]

theorem models_marked : firstModel '' axis ∪ lastModel '' axis = Double.circle := by
  rw [firstModel,lastModel,image_comp,image_comp,image_comp,image_comp,rev_axis,
    ← image_union,whole_line,line_round]

theorem last_end : lastModel (ax (-1)) = firstModel (ax 1) := by
  have u : rev (ax (-1)) = ax 1 := by simp [rev,ax]
  rw [lastModel,comp_apply,comp_apply,comp_apply,u]
  exact congrArg unwrap (inversion_fixes (0:R3) (mem_image_of_mem _ plus))

theorem first_end : lastModel (ax 1) = firstModel (ax (-1)) :=
  congrArg unwrap (inversion_fixes (0:R3) (mem_image_of_mem _ minus))

end
end Tame.Matching
end

/-! ## Intrexagon.DoublePoint -/
section

/-! # Fixing infinity while retaining a plane at one pole

In axis coordinates the image of infinity is off the axis. Scale the transverse
plane to put its transverse coordinate at (1/2,0). A translation along each
fiber takes that point to the pole of inversion. Use the same translation by
−1 on all fibers near the axis. Thus the top face goes into the plane x₀ = 0
near its center, and inversion preserves that plane. -/
namespace Tame.Matching
open Set Function Topology Filter Metric WeakSakuma Poly Double
open scoped OnePoint
noncomputable section
open WeakSakuma.Puncture

private theorem transverse {w : Plane} (n : w ≠ 0) :
    ∃ B : Plane ≃ₜ Plane, B 0 = 0 ∧ B w = (1/2,0) := by
  let e := Complex.equivRealProdCLM
  let z := e.symm w
  have h : z ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr n
  let a : ℂ := 1 / 2 / z
  let B := e.symm.toHomeomorph.trans ((Homeomorph.mulLeft₀ a (div_ne_zero (by norm_num) h)).trans
    e.toHomeomorph)
  refine ⟨B,?_,?_⟩
  · change e (a * e.symm 0) = 0
    simp
  change e (1 / 2 / z * z) = _
  rw [div_mul_cancel₀ _ h]
  ext <;> norm_num [e,Complex.equivRealProdCLM_apply]

theorem reset_axis {y : World} (off : y ∉ line) :
    ∃ A : R3 ≃ₜ R3, A.onePointCongr '' line = line ∧ unwrap (A.onePointCongr y) = ∞ ∧
      ∀ᶠ u in 𝓝 (ax 1), u ∈ cube → (A u).1 = 0 := by
  obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp
    (show y ≠ ∞ from fun e => off (Or.inl e))
  obtain ⟨B,b,e⟩ := transverse (show w.2 ≠ 0 from fun h =>
    off (Or.inr ⟨w.1,congrArg OnePoint.some (Prod.ext rfl h.symm)⟩))
  let f (v : Plane) := 1 + (w.1 - 1) * max 0 (4 * v.1 - 1)
  have c : Continuous f := by unfold f; fun_prop
  let A : R3 ≃ₜ R3 :=
    { toFun := fun x => (x.1 - f (B x.2),B x.2)
      invFun := fun x => (x.1 + f x.2,B.symm x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have t (s : ℝ) : A.onePointCongr (ax s) = (↑(ax (s-1)) : World) := by
    change (↑(A (ax s)) : World) = _
    simp [A,ax,b,f]
  refine ⟨A,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨_,rfl|⟨s,rfl⟩,rfl⟩
      · exact Or.inl rfl
      exact Or.inr ⟨_,(t s).symm⟩
    rintro _ (rfl|⟨s,rfl⟩)
    · exact ⟨_,Or.inl rfl,rfl⟩
    exact ⟨_,Or.inr ⟨s+1,rfl⟩,by rw [t,add_sub_cancel_right]⟩
  · have p : A w = (0,1/2,0) := by
      change (w.1 - f (B w.2),B w.2) = _
      rw [e]
      norm_num [f]
    change Puncture.swap north (toR3.symm (A w + (0,1/2,0))) = ∞
    rw [p,show toR3.symm ((0,1/2,0) + (0,1/2,0)) = north by
      apply toR3.injective; rw [toR3.apply_symm_apply]; norm_num; rfl]
    exact swap_self _
  have small : ∀ᶠ x in 𝓝 (ax 1), (B x.2).1 < 1/4 :=
    (B.continuous.comp continuous_snd).fst.continuousAt.eventually
      (gt_mem_nhds (by simp [ax,b]))
  filter_upwards [small,continuous_fst.continuousAt.eventually
      (lt_mem_nhds (show 0 < (ax 1).1 from one_pos)),
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem
      (show (ax 1).2 ∈ Poly.inner from zero_inner))] with x small pos inn m
  have h := cube_iff.mp m
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos pos] at h
  have a := ((max_choice x.1 ‖x.2‖).resolve_right
    (fun q => (inner_iff.mp inn).ne (q.symm.trans h))).symm.trans h
  change x.1 - f (B x.2) = 0
  unfold f
  rw [a,max_eq_left (by linarith : 4*(B x.2).1-1 ≤ 0)]
  ring

end
end Tame.Matching
end

/-! ## Intrexagon.MatchedTame -/
section

/-! # Restricting the matched homeomorphism to affine space -/
namespace Tame.Double
open Set Function Topology Filter Metric WeakSakuma.Puncture Matching Poly
open scoped OnePoint
noncomputable section

theorem circle_closed : IsClosed circle := by
  rw [← line_round]
  apply unwrap.isClosedMap
  rw [OnePoint.isClosed_iff_of_mem (Or.inl rfl : ∞ ∈ line)]
  have e : OnePoint.some ⁻¹' line = {x : WeakSakuma.R3 | x.2 = 0} := by
    ext x
    simp only [line,mem_preimage,mem_insert_iff,OnePoint.coe_ne_infty,false_or,
      mem_range,OnePoint.coe_injective.eq_iff,mem_ofPred_eq]
    exact ⟨by rintro ⟨s,rfl⟩; rfl,fun h => ⟨x.1,Prod.ext rfl h.symm⟩⟩
  rw [e]
  exact isClosed_eq continuous_snd continuous_const

/-- Keep the behavior of the restricted map near the positive pole.
For tameness only the equality of the two curves is needed. -/
theorem affine {K : Knot} {M : Sphere ≃ₜ Sphere} (h : M '' Turn.track K = circle) :
    ∃ G : Space ≃ₜ Space, G '' range K.curve = roundCircle ∧
      ∀ p : Space, M p = unwrap (ax 1) →
        ∀ᶠ x : Space in 𝓝 p, M x ∈ unwrap '' (OnePoint.some '' cube) → G x 0 = 0 := by
  let N := M.trans unwrap.symm
  have l : N '' Turn.track K = line := by
    change (unwrap.symm ∘ M) '' _ = _
    rw [image_comp,h,← line_round,Homeomorph.image_symm,unwrap.injective.preimage_image]
  have off : N ∞ ∉ line := by
    rw [← l,N.injective.mem_set_image]
    exact OnePoint.infty_notMem_image_coe
  obtain ⟨A,b,c,t⟩ := reset_axis off
  let J := A.onePointCongr.trans unwrap
  obtain ⟨G,g⟩ := restrict (H := N.trans J) c
  refine ⟨G,?_,?_⟩
  · apply OnePoint.coe_injective.image_injective
    change OnePoint.some '' (G '' range K.curve) = circle
    have d : (J ∘ N) '' Turn.track K = circle := by
      rw [image_comp,l]
      change (unwrap ∘ A.onePointCongr) '' line = _
      rw [image_comp,b,line_round]
    rw [image_image,← d,Turn.track,image_image]
    exact image_congr fun x _ => (g x).symm
  have flat : ∀ᶠ z in 𝓝 (↑(ax 1) : World), z ∈ OnePoint.some '' cube →
      ∀ u : Space, J z = ↑u → u 0 = 0 := by
    rw [OnePoint.nhds_coe_eq,eventually_map]
    filter_upwards [t] with z q m u e
    have a := q (OnePoint.coe_injective.mem_set_image.mp m)
    let v := toR3.symm (A z + (0,1/2,0))
    change WeakSakuma.Puncture.swap north v = (↑u : Sphere) at e
    by_cases r : v = north
    · rw [r,swap_self] at e
      exact (OnePoint.infty_ne_coe u e).elim
    rw [swap_of_ne r,OnePoint.coe_injective.eq_iff] at e
    have v0 : v 0 = 0 := (add_zero _).trans a
    rw [← e]
    simp [invAt,v0,north]
  intro p e
  have lim : Tendsto (fun x : Space => N x) (𝓝 p) (𝓝 (↑(ax 1) : World)) := by
    have d : N p = (↑(ax 1) : World) := unwrap.symm_apply_eq.mpr e
    rw [← d]
    exact (N.continuous.comp OnePoint.continuous_coe).tendsto p
  filter_upwards [lim.eventually flat] with x q m
  apply q _ _ (g x)
  obtain ⟨z,hz,r⟩ := m
  change unwrap.symm (M x) ∈ _
  rwa [← r,unwrap.symm_apply_apply]

attribute [local instance] metric

theorem matched_tame {K : Knot} {H : ℕ → Sphere ≃ₜ Sphere} {B : ℕ → Set (Set Sphere)}
    (s : Cells.Shrinking (Turn.track K) circle H B) : IsTame K := by
  obtain ⟨M,g,_⟩ := s.matching
    ((Ray.knot_compact K).image OnePoint.continuous_coe).isClosed circle_closed
  obtain ⟨G,e,_⟩ := affine g
  exact HomeomorphicCircle.tame ⟨G,e⟩

end
end Tame.Double
end

/-! ## Intrexagon.SeamLoop -/
section

/-! # A common loop on the first passage sphere

One planar patch in each chart suffices. We use the same projection
criterion as in the planar case on a small loop and its image. -/
namespace Tame
open Set Function Filter Metric Topology WeakSakuma WeakSakuma.Radial
noncomputable section

namespace PreservesRound
open WeakSakuma.Ambient
variable {G : Space ≃ₜ Space}

/-- A small square in a chart on which both projections are injective
is a common unknot. -/
private theorem graph {w : Plane} {j : Plane → Space} (c : Continuous j)
    (z : ∀ y, (toR3 (j y)).2 = y) {D : Set Plane} (d : D ∈ 𝓝 w)
    (k : InjOn (fun y => (toR3 (G (j y))).2) D) : PreservesRound G := by
  obtain ⟨r,a,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp d
  let u (t : ℝ) := w + r • rim (t : T)
  have f : Continuous u := continuous_const.add
    ((rim_cont.comp (AddCircle.continuous_mk' (1:ℝ))).const_smul r)
  have s : Periodic u 1 := fun t =>
    congrArg (fun y => w + r • rim y) (AddCircle.coe_add_period (1:ℝ) t)
  have i : InjOn u (Ico 0 1) := by
    intro x a' y b' e
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (x := x) (y := y) (by simpa using a') (by simpa using b')).mp
      (rim_inj ((smul_right_inj a.ne').mp (add_left_cancel e)))
  have inside : MapsTo u (Ico 0 1) D := by
    intro t _
    apply m
    unfold u
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg a.le,rim_norm,mul_one]
  have loop (v : Plane → Space) (h : Continuous v) (g : InjOn (fun y => (toR3 (v y)).2) D) :
      IsUnknot (range (v ∘ u)) := by
    apply PairArc.projected_loop _ (h.comp f) (fun t => congrArg v (s t))
    intro x hx y hy e
    exact i hx hy (g (inside hx) (inside hy) (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)))
  apply of_common_loop (loop j c (fun x _ y _ e => (z x).symm.trans (e.trans (z y))))
  rw [← range_comp]
  exact loop (G ∘ j) (G.continuous.comp c) k

theorem of_plane {p : Space} (z : p 0 = 0)
    (h : ∀ᶠ x in 𝓝 p, x 0 = 0 → G x 0 = 0) : PreservesRound G := by
  let j (q : Plane) := toR3.symm (0,q)
  have c : Continuous j := toR3.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have b : j (toR3 p).2 = p := toR3.symm_apply_eq.mpr (Prod.ext z.symm rfl)
  have f := (c.tendsto (toR3 p).2).eventually (b.symm ▸ h :
    ∀ᶠ x in 𝓝 (j (toR3 p).2), x 0 = 0 → G x 0 = 0)
  apply graph c (fun _ => rfl) (show {q | G (j q) 0 = 0} ∈ 𝓝 (toR3 p).2 from f.mono fun _ i => i rfl)
  intro x a y b e
  have q := toR3.injective (Prod.ext ((show G (j x) 0 = 0 from a).trans
    (show G (j y) 0 = 0 from b).symm) e)
  exact congrArg Prod.snd (toR3.symm.injective (G.injective q))

/-- On an affine patch choose the graph plane transverse both to the
projection direction and to its inverse image. -/
theorem piecewise {P : Space ≃ₜ Space} {y : Space} (h : PL.Pieces P)
    (agree : G =ᶠ[𝓝 y] P) : PreservesRound G := by
  obtain ⟨r,pos,w⟩ := Metric.mem_nhds_iff.mp agree
  obtain ⟨a,D,sub,o,⟨p,m⟩,eq⟩ := Poly.Form.branch
    (show Poly.Form (closedBall y r) P from h _ (isCompact_closedBall _ _))
    P.continuous.continuousOn isOpen_ball ⟨_,mem_ball_self pos⟩ ball_subset_closedBall
  have i := Poly.affine_inj (P.injective.injOn.congr eq) (o.mem_nhds m)
  have l := a.linear_injective_iff.mpr i
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp l
    (toR3L.symm e₁)
  have n : toR3L v ≠ 0 := by
    intro t
    rw [toR3L.map_eq_zero_iff.mp t,map_zero] at hv
    have k := toR3L.symm.map_eq_zero_iff.mp hv.symm
    exact one_ne_zero (congrArg Prod.fst k)
  obtain ⟨L,b,t⟩ := pivot₁ n
  let j (u : Plane) := toR3L.symm (L (toR3L p) - L (0,u),u)
  have c : Continuous j := toR3L.symm.continuous.comp
    ((continuous_const.sub (L.continuous_of_finiteDimensional.comp
      (continuous_const.prodMk continuous_id))).prodMk continuous_id)
  have level (x : ℝ) (u : Plane) : L (x,u) = x + L (0,u) := by
    rw [show (x,u) = x • e₁ + (0,u) by simp [e₁],map_add,map_smul,b,smul_eq_mul,mul_one]
  have j0 : j (toR3L p).2 = p := by
    apply toR3L.injective
    unfold j
    rw [toR3L.apply_symm_apply]
    exact Prod.ext (sub_eq_of_eq_add (level _ _)) rfl
  have d : j ⁻¹' D ∈ 𝓝 (toR3L p).2 := c.continuousAt.preimage_mem_nhds (by rw [j0]; exact o.mem_nhds m)
  apply graph c (fun _ => rfl) d
  intro x hx y hy e
  let s := G (j x) 0 - G (j y) 0
  have diff : j x - j y = s • v := by
    apply l
    rw [map_smul,hv,show a.linear (j x - j y) = a (j x) - a (j y) from a.linear_apply_vsub _ _]
    have ax : G (j x) = a (j x) := (show G _ = _ from w (sub hx)).trans (eq hx)
    have ay : G (j y) = a (j y) := (show G _ = _ from w (sub hy)).trans (eq hy)
    change a (j x) - a (j y) = _
    rw [← ax,← ay]
    apply toR3L.injective
    rw [map_sub,map_smul,toR3L.apply_symm_apply]
    exact Prod.ext (mul_one s).symm (by rw [Prod.snd_sub,Prod.smul_snd]; change
      (toR3 (G (j x))).2 - (toR3 (G (j y))).2 = s • (0:Plane); rw [smul_zero]; exact sub_eq_zero.mpr e)
  have lz (u) : L (toR3L (j u)) = L (toR3L p) := by
    unfold j
    rw [toR3L.apply_symm_apply,level,sub_add_cancel]
  have q := congrArg (fun x => L (toR3L x)) diff
  simp only [map_sub,lz,sub_self,map_smul,smul_eq_mul] at q
  rw [(mul_eq_zero.mp q.symm).resolve_right t,zero_smul] at diff
  exact congrArg Prod.snd (toR3L.symm.injective (sub_eq_zero.mp diff))

end PreservesRound

/-- An initial passage chart can be chosen PL except for a correction
supported near the two marks. Flatten its boundary at the second mark. -/
theorem View.initial_plane {K : Knot} (c : ∀ t, View.BoxAt K t) :
    ∃ (H : Space ≃ₜ R3) (a b : ℝ) (F : Space ≃ₜ Space), PL.Made H ∧ View.Shell K H a b ∧
      PreservesRound F ∧ ∀ᶠ x in 𝓝 (K.curve b), x ∈ View.skin H ↔ F x 0 = 0 := by
  obtain ⟨G,a,b,m,i,j,k,_,s⟩ := c 0 1 one_pos
  have q : View.Shell K G a b := ⟨i.trans j,k,s⟩
  have z : (View.marks K a b).Finite := (finite_singleton _).insert _
  obtain ⟨r,h⟩ := z.isCompact.isBounded.subset_ball 0
  obtain ⟨P,E,u,v,_,fix,l⟩ :=
    q.adjust m isOpen_ball h (Q:=univ) univ_mem
  obtain ⟨y,far⟩ := NormedSpace.exists_lt_norm ℝ Space r
  let H := E.trans P
  let w := H (K.curve b)
  let A := (P.trans (Poly.straighten w)).trans toR3.symm
  have hA : PL.Pieces A := (PL.linear toR3L).symm.1.comp
    ((show PL.Pieces (Poly.straighten w) from fun _ _ =>
      (Poly.straighten_form w).1.mono (subset_univ _)).comp u.1 P.continuous)
    (P.trans (Poly.straighten w)).continuous
  refine ⟨H,a,b,E.trans A,v.trans u.made,l,?_,?_⟩
  · apply PreservesRound.piecewise (y := y) hA
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds far)] with x a
    exact congrArg A (fix (by simp only [mem_compl_iff,mem_ball,dist_zero_right]; exact a.not_gt))
  exact (H.continuous.tendsto _).eventually (Poly.straighten_at w)

end
end Tame
end

/-! ## Intrexagon.MatchFinish -/
section

/-! # A shrinking matched subdivision between the knot and a round circle -/
namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u t l r : ℝ} {A B I O : Set Sphere}
  {e f : Plane → R3} {w k : R3 → Sphere} {h j : Sphere → Sphere} {x : R3}
open Tame.Cut
attribute [local instance] Double.metric
variable {F : Set Sphere}
variable {h₁ h₂ : Sphere → Sphere}

theorem full_turn (p : Cell K H S I O a b) :
    arc K a b ∪ arc K b (a+1) = Turn.track K := by
  rw [arc,arc,← image_union,Icc_union_Icc_eq_Icc p.lt.le p.short.le]
  apply Subset.antisymm
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨_,⟨t,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨n,m,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ) < 1) x a
  exact ⟨_,Ico_subset_Icc_self m,(show Periodic (onK K) 1 from period K).sub_zsmul_eq n⟩

theorem start_frames (p : Cell K H S I O a b) (c : ∀ t, View.BoxAt K t) :
    ∃ h, Frame K H S I O a b firstModel h ∧ Frame K H S O I b (a+1) lastModel h ∧
      Fit h (closure I ∪ closure O) (firstModel '' box ∪ lastModel '' box) := by
  obtain ⟨_,_,_,_,_,_,_,_,w,d⟩ := divide p c
  have z := d.aligned
  let f := firstModel ∘ invFunOn w box
  have t : Fit f (closure I) (firstModel '' box) := first_model.comp (z.full.inverse box_compact)
  have q : Frame K H S I O a b firstModel f :=
    per_cell (α := id) p t z.full (fun _ i => congrArg firstModel (z.full.left i))
      first_model continuous_id injective_id (mapsTo_id _) z.full z.border z.start z.finish
  obtain ⟨j,s,n⟩ := fill_ball p.swap last_model (h := f) (by rw [models_seam]; exact q.border)
  obtain ⟨h,A,k,o⟩ := t.glue s isClosed_closure isClosed_closure
    (by rw [p.split.inter]; exact n.symm)
    (by rw [p.split.inter,models_meet,q.border.image])
  have m := q.congr k.symm
  exact ⟨h,m,⟨p.swap,last_model,s.congr o.symm,by rw [models_seam]; exact m.border,
    m.right.trans last_end.symm,by rw [period,m.left,first_end]⟩,A⟩

/-- Carry the initial seam through every refinement. Its two poles
are the endpoints of the two marked diameters. -/
theorem shrink_seam (K : Knot) (no : ¬ Minor.HasCertificate K) (c : ∀ t, View.BoxAt K t) :
    ∃ H B, Cells.Shrinking (Turn.track K) Double.circle H B ∧
      ∃ (S : Set Space) (p : Space) (F : Space ≃ₜ Space),
        p ∈ S ∧ PreservesRound F ∧
        (∀ᶠ x in 𝓝 p, x ∈ S ↔ F x 0 = 0) ∧
        ∀ n, H n p = firstModel (ax 1) ∧ MapsTo (H n) (surface S) (firstModel '' cube) := by
  obtain ⟨G,a,b,T,m,z,u,v⟩ := View.initial_plane c
  obtain ⟨I,O,p⟩ := Subdivision.cell m z.links z.lt z.short
  obtain ⟨h,q,r,F⟩ := start_frames p c
  have w := (Assembly.active q).join (Assembly.active r) F
    (by rw [p.split.inter,inter_self]) subset_union_left
  rw [p.split.full,models_cover,models_marked,full_turn p] at w
  let s : Stage K (Turn.track K) Double.circle (surface (View.skin G)) := ⟨h,_,w⟩
  obtain ⟨H,B,t,e⟩ := s.sequence c no
  refine ⟨H,B,t,_,K.curve b,T,View.Links.last z.links,u,v,fun n =>
    ⟨(e n p.last).trans q.right,?_⟩⟩
  exact fun x i => (e n i).symm ▸ q.border.maps i

theorem shrinking (K : Knot) (no : ¬ HasTrefoilHexagon K) (c : ∀ t, View.BoxAt K t) :
    ∃ H B, Cells.Shrinking (Turn.track K) Double.circle H B := by
  obtain ⟨H,B,s,_⟩ := shrink_seam K (fun h => no h.inscribed) c
  exact ⟨H,B,s⟩

end
end Tame.Matching
end

/-! ## Intrexagon.ChartComplete -/
section

/-! # Straightening in the absence of an inscribed trefoil -/
namespace Tame.View
open Set Filter Topology Matching Poly
open scoped OnePoint
attribute [local instance] Double.metric
noncomputable section

/-- The passage boxes suffice for tameness under the no-inscription
hypothesis. The matching and its inverse converge uniformly. -/
theorem chart_criterion : ChartCriterion := by
  intro K no boxes
  obtain ⟨H,B,h⟩ := Matching.shrinking K no boxes
  exact Double.matched_tame h

/-- On the initial seam the limit agrees with the pole and the two
boundary charts. One common loop upgrades the result to an ambient isotopy. -/
theorem unknot_of_boxes (K : Knot) (no : ¬ Minor.HasCertificate K) (c : ∀ t, BoxAt K t) :
    IsUnknot (range K.curve) := by
  obtain ⟨H,B,t,S,p,F,m,r,z,f⟩ := shrink_seam K no c
  obtain ⟨M,h,l,_⟩ := t.matching ((Ray.knot_compact K).image OnePoint.continuous_coe).isClosed
    Double.circle_closed
  have pole : M p = firstModel (ax 1) :=
    tendsto_nhds_unique (l.tendsto_at _) (tendsto_const_nhds.congr fun n => (f n).1.symm)
  have edge : MapsTo M (Subdivision.surface S) (firstModel '' Poly.cube) :=
    fun x i => (cube_compact.image
      (unwrap.continuous.comp OnePoint.continuous_coe)).isClosed.mem_of_tendsto
        (l.tendsto_at x) (Eventually.of_forall fun n => (f n).2 i)
  obtain ⟨G,e,q⟩ := Double.affine h
  have u : PreservesRound (F.symm.trans G) := by
    apply PreservesRound.of_plane (z.self_of_nhds.mp m)
    have d := F.symm.continuous.tendsto (F p)
    rw [F.symm_apply_apply] at d
    filter_upwards [d.eventually z,d.eventually (q p pole)] with y i j a
    apply j
    rw [← image_comp]
    exact edge (mem_image_of_mem OnePoint.some (i.mpr (by rwa [F.apply_symm_apply])))
  have k := r.comp u
  change PreservesRound ((F.trans F.symm).trans G) at k
  rw [F.self_trans_symm] at k
  exact (show PreservesRound G from k).pullback (by rw [e]; exact AmbientIsotopic.refl _)

end
end Tame.View
end

end
