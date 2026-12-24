module

import PlaneFiniteApprox
import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Path
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Algebra.Group.ZPow

@[expose] public section

section

namespace WeakSakuma
open Set Topology
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

variable {X : Type*} [TopologicalSpace X]

def IsSpanningDisk (C : 𝕋₁ → X) (D : 𝕋₁ × I → X) : Prop :=
  Continuous D ∧ (∀ s, D (s,0) = C s) ∧
    ∀ p q, D p = D q ↔ p = q ∨ p.2 = 1 ∧ q.2 = 1

end
end WeakSakuma

end

section

namespace WeakSakuma.Tower
open Set Function Topology
noncomputable section

variable {D : Type*} [TopologicalSpace D]

section Factor
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

theorem injective_of_section [PreconnectedSpace E] {q : E → X} (cover : IsCoveringMap q)
    {s : X → E} (cs : Continuous s) (hs : ∀ x, q (s x) = x) : Injective q := by
  intro x y h
  have eq : s ∘ q = id := cover.eq_of_comp_eq (cs.comp cover.continuous) continuous_id
    (funext fun z => hs (q z)) (s (q x)) (congrArg s (hs _))
  exact (congrFun eq x).symm.trans ((congrArg s h).trans (congrFun eq y))

end Factor

structure Stage (D : Type*) [TopologicalSpace D] where
  X : Type
  [top : TopologicalSpace X]
  [haus : T2Space X]
  f : D → X
  cf : Continuous f

attribute [instance] Stage.top Stage.haus

structure ConnectedCover (X : Type) [TopologicalSpace X] where
  E : Type
  [top : TopologicalSpace E]
  [haus : T2Space E]
  [conn : ConnectedSpace E]
  q : E → X
  cov : IsCoveringMap q
  onto : Surjective q
  multi : ¬ Injective q

attribute [instance] ConnectedCover.top ConnectedCover.haus ConnectedCover.conn

def ConnectedCover.Two {X : Type} [TopologicalSpace X] (p : ConnectedCover X) : Prop :=
  ∀ x, ∃ u v, u ≠ v ∧ p.q u = x ∧ p.q v = x ∧ ∀ y, p.q y = x → y = u ∨ y = v

structure Ascent (A B : Stage D) where
  p : ConnectedCover A.X
  j : B.X → p.E
  cj : Continuous j
  inj : Injective j
  lift : ∀ x, p.q (j (B.f x)) = A.f x
  full : Surjective A.f

variable {A B C : Stage D} {ι : Type*}

theorem Ascent.down (u : Ascent A B) {x y : D} (eq : B.f x = B.f y) : A.f x = A.f y :=
  (u.lift x).symm.trans ((congrArg (u.p.q ∘ u.j) eq).trans (u.lift y))

theorem Ascent.loss [CompactSpace D] (u : Ascent A B) :
    ∃ x y, A.f x = A.f y ∧ B.f x ≠ B.f y := by
  by_contra! h
  obtain ⟨r,hr⟩ := u.full.hasRightInverse
  let s := u.j ∘ B.f ∘ r
  have eq : s ∘ A.f = u.j ∘ B.f :=
    funext fun x => congrArg u.j (h _ _ (hr _))
  have cs : Continuous s := (IsQuotientMap.of_surjective_continuous u.full A.cf).continuous_iff.mpr
    (eq.symm ▸ (u.cj.comp B.cf))
  exact u.p.multi (injective_of_section u.p.cov cs (fun x => (u.lift _).trans (hr x)))

theorem Ascent.propagate (u : Ascent A B) {S : Set (D × D)} (conn : IsPreconnected S)
    (base : ∀ p ∈ S, A.f p.1 = A.f p.2) {a : D × D}
    (ha : a ∈ S) (eq : B.f a.1 = B.f a.2) :
    ∀ p ∈ S, B.f p.1 = B.f p.2 := by
  let r : D × D → u.p.E := fun p => u.j (B.f p.1)
  let s : D × D → u.p.E := fun p => u.j (B.f p.2)
  have cr : Continuous r := u.cj.comp (B.cf.comp continuous_fst)
  have cs : Continuous s := u.cj.comp (B.cf.comp continuous_snd)
  have both : EqOn (u.p.q ∘ r) (u.p.q ∘ s) S := fun p hp =>
    (u.lift p.1).trans ((base p hp).trans (u.lift p.2).symm)
  have same := u.p.cov.eqOn_of_comp_eqOn conn cr.continuousOn cs.continuousOn
    both ha (congrArg u.j eq)
  exact fun p hp => u.inj (same hp)

def Survives (P : ι → Set (D × D)) (A : Stage D) (i : ι) : Prop :=
  ∃ p ∈ P i, A.f p.1 = A.f p.2

structure Tracks (P : ι → Set (D × D)) (A : Stage D) : Prop where
  covers : ∀ x y, A.f x = A.f y → ∃ i, (x,y) ∈ P i
  whole : ∀ i, Survives P A i → ∀ p ∈ P i, A.f p.1 = A.f p.2

variable {P : ι → Set (D × D)}

theorem Tracks.up (h : Tracks P A) (conn : ∀ i, IsPreconnected (P i))
    (u : Ascent A B) : Tracks P B where
  covers x y eq := h.covers x y (u.down eq)
  whole i hi := by
    obtain ⟨p,hp,eq⟩ := hi
    exact u.propagate (conn i) (h.whole i ⟨p,hp,u.down eq⟩) hp eq

section Count
variable [Fintype ι]

def alive (P : ι → Set (D × D)) (A : Stage D) : Finset ι := by
  classical
  exact Finset.univ.filter (Survives P A)

theorem mem_alive {i : ι} : i ∈ alive P A ↔ Survives P A i := by
  classical
  simp [alive]

theorem Tracks.decrease [CompactSpace D] (h : Tracks P A)
    (conn : ∀ i, IsPreconnected (P i)) (u : Ascent A B) :
    (alive P B).card < (alive P A).card := by
  have sub : alive P B ⊆ alive P A := by
    intro i hi
    obtain ⟨p,hp,eq⟩ := mem_alive.mp hi
    exact mem_alive.mpr ⟨p,hp,u.down eq⟩
  obtain ⟨x,y,eq,loss⟩ := u.loss
  obtain ⟨i,hi⟩ := h.covers x y eq
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  exact ⟨i,mem_alive.mpr ⟨(x,y),hi,eq⟩,fun hs =>
    loss ((h.up conn u).whole i (mem_alive.mp hs) (x,y) hi)⟩

end Count

section Triangles

variable {n : ℕ} (A : Stage D) (U : Fin n → Set D)

def coincidences (i : Fin n × Fin n) : Set (D × D) :=
  {p | p.1 ∈ U i.1 ∧ p.2 ∈ U i.2 ∧ A.f p.1 = A.f p.2}

theorem tracks_initial (cover : ∀ x, ∃ i, x ∈ U i) :
    Tracks (coincidences A U) A where
  covers x y eq := by
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨j,hj⟩ := cover y
    exact ⟨(i,j),hi,hj,eq⟩
  whole _ _ _ hp := hp.2.2

end Triangles

open unitInterval

theorem contractible_lift [ContractibleSpace D] {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {q : E → X} (cov : IsCoveringMap q) (onto : Surjective q)
    (f : D → X) (cf : Continuous f) :
    ∃ g : D → E, Continuous g ∧ ∀ y, q (g y) = f y := by
  obtain ⟨x,hom⟩ := (id_nullhomotopic D).comp_right (⟨f,cf⟩ : C(D,X))
  obtain ⟨H⟩ := hom.symm
  obtain ⟨e,he⟩ := onto x
  let t := ContinuousMap.const D e
  have zero : ∀ y, H (0,y) = q (t y) := fun y => (H.map_zero_left y).trans he.symm
  let G := cov.liftHomotopy H.toContinuousMap t zero
  refine ⟨fun y => G (1,y),G.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  exact fun y => (congrFun (cov.liftHomotopy_lifts H.toContinuousMap t zero)
    (1,y)).trans (H.map_one_left y)

end
end WeakSakuma.Tower

end

section

namespace WeakSakuma.Terminal

open Module
noncomputable section

abbrev Bit := ZMod 2
abbrev Bits (I : Type) := I → Bit
abbrev Vec (n : ℕ) := Bits (Fin n)

variable {I J : Type} [Fintype I] [Fintype J]

def atom {A : Type} [Fintype A] (i : A) : Bits A := Pi.basisFun Bit A i

def Across (d : Bits I →ₗ[Bit] Bits J) (i j : J) : Prop :=
  ∃ e : I, d (atom e) = atom i + atom j

def Joined (d : Bits I →ₗ[Bit] Bits J) : Prop :=
  ∃ root : J, ∀ j, Relation.ReflTransGen (Across d) root j

theorem cancel_bit {x y : Bit} (h : x + y = 0) : x = y :=
  (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two y)

theorem propagate (d : Bits I →ₗ[Bit] Bits J) {φ : Dual Bit (Bits J)}
    (cycle : d.dualMap φ = 0) {i j : J} (path : Relation.ReflTransGen (Across d) i j) :
    φ (atom i) = φ (atom j) := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,he⟩ := step
    have z : φ (d (atom e)) = 0 := DFunLike.congr_fun cycle (atom e)
    rw [he, map_add] at z
    exact ih.trans (cancel_bit z)

theorem full_rank {d : Bits I →ₗ[Bit] Bits J} (conn : Joined d)
    (single : ∃ (e : I) (j : J), d (atom e) = atom j) :
    finrank Bit (LinearMap.range d) = Fintype.card J := by
  obtain ⟨root,paths⟩ := conn
  obtain ⟨e,j,he⟩ := single
  have zero : LinearMap.ker d.dualMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro φ h
    have z : φ (d (atom e)) = 0 := DFunLike.congr_fun h (atom e)
    rw [he] at z
    apply (Pi.basisFun Bit J).ext
    intro i
    exact ((propagate d h (paths i)).symm.trans (propagate d h (paths j))).trans z
  have h := d.dualMap.finrank_range_add_finrank_ker
  rw [zero, LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, finrank_pi] at h
  simpa using h

structure Skeleton where
  v : ℕ
  e : ℕ
  f : ℕ
  left : Fin e → Fin v
  right : Fin e → Fin v
  i : Fin f → Fin e
  j : Fin f → Fin e
  k : Fin f → Fin e

def readBit {A : Type} (i : A) : Bits A →ₗ[Bit] Bit := LinearMap.proj i

namespace Skeleton
variable (S : Skeleton)

def d₀ : Vec S.v →ₗ[Bit] Vec S.e :=
  LinearMap.pi fun a => readBit (S.left a) + readBit (S.right a)

def d₁ : Vec S.e →ₗ[Bit] Vec S.f :=
  LinearMap.pi fun b => readBit (S.i b) + readBit (S.j b) + readBit (S.k b)

def chi : ℤ := S.v - (S.e : ℤ) + S.f

def Ends (e : Fin S.e) (u v : Fin S.v) : Prop :=
  (S.left e = u ∧ S.right e = v) ∨ (S.left e = v ∧ S.right e = u)

def Triangles : Prop :=
  ∀ t, ∃ u v w, S.Ends (S.i t) u v ∧ S.Ends (S.j t) v w ∧ S.Ends (S.k t) w u

def AllExact : Prop :=
  ∀ x : Fin S.e → Bit, (∀ t, x (S.i t) + x (S.j t) + x (S.k t) = 0) →
    ∃ y : Fin S.v → Bit, ∀ a, y (S.left a) + y (S.right a) = x a

theorem allExact_iff :
    S.AllExact ↔ LinearMap.ker S.d₁ ≤ LinearMap.range S.d₀ := by
  constructor
  · intro h x hx
    obtain ⟨y,hy⟩ := h x (congrFun (LinearMap.mem_ker.mp hx))
    exact ⟨y,funext hy⟩
  · intro h x hx
    obtain ⟨y,hy⟩ := h (show x ∈ LinearMap.ker S.d₁ from LinearMap.mem_ker.mpr (funext hx))
    exact ⟨y,congrFun hy⟩

theorem onEnds {a u v} (ends : S.Ends a u v) (y : Vec S.v) :
    S.d₀ y a = y u + y v := by
  change y (S.left a) + y (S.right a) = _
  rcases ends with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q]
  rw [p,q,add_comm]

theorem complex (tri : S.Triangles) :
    LinearMap.range S.d₀ ≤ LinearMap.ker S.d₁ := by
  rintro _ ⟨y,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext t
  obtain ⟨u,v,w,p,q,r⟩ := tri t
  change S.d₀ y (S.i t) + S.d₀ y (S.j t) + S.d₀ y (S.k t) = 0
  rw [S.onEnds p,S.onEnds q,S.onEnds r]
  have l : y u + y v + (y v + y w) + (y w + y u) =
      (y u + y u) + (y v + y v) + (y w + y w) := by ac_rfl
  simp only [l,ZModModule.add_self]

theorem vertex_lower (v : Fin S.v) :
    1 ≤ finrank Bit (LinearMap.ker S.d₀) := by
  let const : Bit →ₗ[Bit] Vec S.v := LinearMap.pi fun _ => LinearMap.id
  have into (x : Bit) : const x ∈ LinearMap.ker S.d₀ := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact ZModModule.add_self x
  have inj : Function.Injective (const.codRestrict _ into) :=
    fun _ _ h => congrFun (congrArg Subtype.val h) v
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj

theorem edgeRank :
    finrank Bit (LinearMap.range S.d₁) + finrank Bit (LinearMap.ker S.d₁) = S.e := by
  simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using S.d₁.finrank_range_add_finrank_ker

theorem vertexRank :
    finrank Bit (LinearMap.range S.d₀) + finrank Bit (LinearMap.ker S.d₀) = S.v := by
  simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using S.d₀.finrank_range_add_finrank_ker

end Skeleton

end
end WeakSakuma.Terminal

end

section

namespace WeakSakuma
open unitInterval
variable {X : Type*} [TopologicalSpace X]

def Fills (u : I → X) : Prop :=
  ∃ H : I × I → X, Continuous H ∧ (∀ t, H (0,t) = u t) ∧
    (∀ t, H (1,t) = H (1,0)) ∧ (∀ s, H (s,0) = H (s,1))

theorem Fills.map {u : I → X} (h : Fills u) {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} (cf : Continuous f) : Fills (f ∘ u) := by
  obtain ⟨H,c,z,o,e⟩ := h
  exact ⟨f ∘ H, cf.comp c, fun t => congrArg f (z t), fun t => congrArg f (o t),
    fun s => congrArg f (e s)⟩

theorem Fills.of_homotopy {u v : I → X} (h : Fills u) (H : I × I → X)
    (c : Continuous H) (z : ∀ t, H (0,t) = u t) (o : ∀ t, H (1,t) = v t)
    (e : ∀ s, H (s,0) = H (s,1)) : Fills v := by
  obtain ⟨G,cG,zG,oG,eG⟩ := h
  let U : C(I, X) := ⟨u, by
    rw [← funext z]
    exact c.comp (continuous_const.prodMk continuous_id)⟩
  let V : C(I, X) := ⟨v, by
    rw [← funext o]
    exact c.comp (continuous_const.prodMk continuous_id)⟩
  let P (f : C(I, X)) := f 0 = f 1
  let A : ContinuousMap.HomotopyWith U V P :=
    { toFun := H, continuous_toFun := c, map_zero_left := z, map_one_left := o, prop' := e }
  let B : ContinuousMap.HomotopyWith U (ContinuousMap.const I (G (1,0))) P :=
    { toFun := G, continuous_toFun := cG, map_zero_left := zG, map_one_left := oG, prop' := eG }
  let F := A.symm.trans B
  exact ⟨F, F.continuous, F.map_zero_left,
    fun t => (F.map_one_left t).trans (F.map_one_left 0).symm, F.prop'⟩

open Set

theorem fills_iff {x : X} (p : Path x x) : Fills p ↔ Path.Homotopic p (Path.refl x) := by
  constructor
  · rintro ⟨H,c,z,o,e⟩
    let A : (⟨p,p.continuous⟩ : C(I,X)).Homotopy (ContinuousMap.const I (H (1,0))) :=
      ⟨⟨H,c⟩,z,o⟩
    let r : Path x (H (1,0)) := (A.evalAt 0).cast p.source.symm rfl
    have k : (p.trans r).Homotopic r := by
      obtain ⟨h⟩ := Path.Homotopic.map_trans_evalAt A Path.id
      refine Path.Homotopic.trans ?_ (Path.Homotopic.trans_refl r)
      refine ⟨(h.pathCast p.source.symm rfl).cast ?_ rfl⟩
      rw [Path.cast_trans _ _ _ p.target.symm]
      have eq : (A.evalAt 1).cast p.target.symm rfl = r :=
        Path.ext (funext fun t => (e t).symm)
      rw [eq]
      rfl
    have back := Path.Homotopic.trans_symm r
    exact (Path.Homotopic.trans_refl p).symm.trans
      (((Path.Homotopic.refl p).hcomp back.symm).trans
        ((Path.Homotopic.trans_assoc p r r.symm).symm.trans
          ((k.hcomp (Path.Homotopic.refl _)).trans back)))
  · rintro ⟨F⟩
    exact ⟨F,F.continuous_toFun,F.map_zero_left,
      fun t => (F.map_one_left t).trans (F.map_one_left 0).symm,
      fun s => (Path.Homotopy.source F s).trans (Path.Homotopy.target F s).symm⟩

end WeakSakuma

end

section

namespace WeakSakuma
noncomputable section
abbrev T := AddCircle (1:ℝ)
abbrev Tor := T × T
abbrev I := unitInterval

def modOne (x : ℝ) : T := x

theorem modOne_cont : Continuous modOne := AddCircle.continuous_mk' (1:ℝ)

@[simp] theorem modOne_zero : modOne 0 = 0 := AddCircle.coe_zero (1:ℝ)

@[simp] theorem modOne_integer (n : ℤ) : modOne n = 0 :=
  (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simp⟩

theorem modOne_add (a b : ℝ) : modOne (a+b) = modOne a + modOne b :=
  AddCircle.coe_add _ _ _

theorem modOne_zmul (n : ℤ) (a : ℝ) : modOne (n*a) = n • modOne a := by
  rw [← zsmul_eq_mul]
  exact AddCircle.coe_zsmul _

def torusLoop (n m : ℤ) (t : I) : Tor := (modOne (n*t.val), modOne (m*t.val))

@[simp] theorem torusLoop_zero (n m : ℤ) : torusLoop n m 0 = (0,0) := by
  simp [torusLoop]

@[simp] theorem torusLoop_one (n m : ℤ) : torusLoop n m 1 = (0,0) := by
  simp [torusLoop]

theorem torusLoop_cont (n m : ℤ) : Continuous (torusLoop n m) :=
  (modOne_cont.comp (continuous_const.mul continuous_subtype_val)).prodMk
    (modOne_cont.comp (continuous_const.mul continuous_subtype_val))

def twist (m : ℤ) (s : T) : Tor := (s, m • s)

theorem torusLoop_unit (m : ℤ) (t : I) :
    torusLoop 1 m t = twist m (modOne t.val) := by
  simp [torusLoop,twist,modOne_zmul]

variable {X : Type*} [TopologicalSpace X] {f : Tor → X}

def canonical (cf : Continuous f) (n m : ℤ) : Path (f (0,0)) (f (0,0)) where
  toFun := f ∘ torusLoop n m
  continuous_toFun := cf.comp (torusLoop_cont n m)
  source' := by simp
  target' := by simp

def interp (a : I → ℝ) (n : ℤ) (z : I × I) :=
  (1-z.1.val) * a z.2 + z.1.val * (n*z.2.val)

theorem interp_cont {a : I → ℝ} (h : Continuous a) (n : ℤ) :
    Continuous (interp a n) := by unfold interp; fun_prop

theorem interp_closed {a : I → ℝ} {n : ℤ} (e : a 1 = a 0 + n) (s : I) :
    modOne (interp a n (s,0)) = modOne (interp a n (s,1)) := by
  have eq : interp a n (s,1) = interp a n (s,0) + n := by
    simp [interp,e]
    ring
  rw [eq,modOne_add,modOne_integer,add_zero]

def liftPair (a b : I → ℝ) (t : I) : Tor := (modOne (a t),modOne (b t))

def linearSeg (x : ℝ) (n : ℤ) : Path x (x+n) where
  toFun t := x + n * t.val
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def brokenSeg (n k : ℤ) : I → ℝ :=
  (linearSeg 0 n).trans (linearSeg (0+n) k)

theorem brokenSeg_cont (n k : ℤ) : Continuous (brokenSeg n k) :=
  ((linearSeg 0 n).trans (linearSeg (0+n) k)).continuous

theorem brokenSeg_diff (n k : ℤ) :
    brokenSeg n k 1 = brokenSeg n k 0 + ↑(n+k) := by
  simp [brokenSeg]

theorem canonical_concat (cf : Continuous f) (n m k l : ℤ) :
    (⇑((canonical cf n m).trans (canonical cf k l))) =
      f ∘ liftPair (brokenSeg n k) (brokenSeg m l) := by
  funext t
  simp only [Function.comp_apply, liftPair, brokenSeg, Path.trans_apply]
  split
  · simp [canonical,torusLoop,linearSeg]
  · simp [canonical,torusLoop,linearSeg,modOne_add]

end
end WeakSakuma

end

section

namespace WeakSakuma
open Set Metric
noncomputable section

def squareParam (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1/4 then (1-8*t,1)
  else if t ≤ 1/2 then (-1,3-8*t)
  else if t ≤ 3/4 then (8*t-5,-1)
  else (1,8*t-7)

theorem squareParam_cont : Continuous squareParam := by
  have c : Continuous (fun t : ℝ => if t ≤ 3/4 then (8*t-5,(-1 : ℝ))
      else (1,8*t-7)) := by
    refine continuous_if_le continuous_id continuous_const
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
    intro x h
    change x = 3/4 at h
    norm_num [h]
  have b : Continuous (fun t : ℝ => if t ≤ 1/2 then ((-1 : ℝ),3-8*t)
      else if t ≤ 3/4 then (8*t-5,-1) else (1,8*t-7)) := by
    refine continuous_if_le continuous_id continuous_const
      (Continuous.continuousOn (by fun_prop)) c.continuousOn ?_
    intro x h
    change x = 1/2 at h
    norm_num [h]
  unfold squareParam
  refine continuous_if_le continuous_id continuous_const
    (Continuous.continuousOn (by fun_prop)) b.continuousOn ?_
  intro x h
  change x = 1/4 at h
  norm_num [h]

theorem squareParam_end : squareParam 0 = squareParam 1 := by
  norm_num [squareParam]

theorem diagonal_norm (k v : ℝ) : ‖(k+v,k-v)‖ = |k| + |v| := by
  simp only [Prod.norm_mk,Real.norm_eq_abs,abs_eq_max_neg,sub_eq_add_neg,neg_add,neg_neg]
  rw [max_max_max_comm,max_add_add_left,max_add_add_left,max_comm (-v),max_add_add_right]

theorem diagonal_coords (p : ℝ × ℝ) : ∃ k v : ℝ, p = (k+v,k-v) := by
  refine ⟨(p.1+p.2)/2,p.1-(p.1+p.2)/2,?_⟩
  rw [add_sub_cancel,sub_sub_eq_add_sub,← two_mul,mul_div_cancel₀ _ two_ne_zero,add_sub_cancel_left]

theorem square_lower {t : ℝ} (h : 1/2 ≤ t) :
    squareParam t = (4*t-3+(1-|4*t-3|),4*t-3-(1-|4*t-3|)) := by
  rcases h.eq_or_lt with rfl|h
  · norm_num [squareParam]
  rw [squareParam,ite_eq_right (by linarith : ¬ t ≤ 1/4)]
  rw [ite_eq_right h.not_ge]
  split
  · rw [abs_of_nonpos (by linarith : 4*t-3 ≤ 0)]
    apply Prod.ext <;> dsimp <;> ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ 4*t-3)]
    apply Prod.ext <;> dsimp <;> ring

theorem square_upper {t : ℝ} (h : t ≤ 1/2) :
    squareParam t = (1-4*t-(1-|1-4*t|),1-4*t+(1-|1-4*t|)) := by
  rw [squareParam,ite_eq_left h]
  split
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-4*t)]
    apply Prod.ext <;> dsimp <;> ring
  · rw [abs_of_nonpos (by linarith : 1-4*t ≤ 0)]
    apply Prod.ext <;> dsimp <;> ring

theorem square_times {k : ℝ} (m : |k| ≤ 1) :
    (1-k)/4 ∈ Icc (0:ℝ) 1 ∧ (3+k)/4 ∈ Icc (0:ℝ) 1 ∧
    squareParam ((1-k)/4) = (k-(1-|k|),k+(1-|k|)) ∧
    squareParam ((3+k)/4) = (k+(1-|k|),k-(1-|k|)) := by
  obtain ⟨l,r⟩ := abs_le.mp m
  have u : (1-k)/4 ≤ 1/2 := by linarith
  have v : 1/2 ≤ (3+k)/4 := by linarith
  refine ⟨⟨div_nonneg (sub_nonneg.mpr r) (by norm_num),u.trans (by norm_num)⟩,
    ⟨le_trans (by norm_num) v,by linarith⟩,?_⟩
  rw [square_upper u,square_lower v,
    mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),sub_sub_cancel,
    mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem diagonal_center (k v : ℝ) : (k+v+(k-v))/2 = k := by
  rw [add_add_sub_cancel,← two_mul,mul_div_cancel_left₀ _ two_ne_zero]

def squareRead (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ p.2 then (1-(p.1+p.2)/2)/4 else (3+(p.1+p.2)/2)/4

theorem square_on_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖squareParam t‖ = 1 ∧ squareRead (squareParam t) = t := by
  have n (x y : ℝ) : ‖(x,y)‖ = ‖(y,x)‖ := max_comm ..
  have f : (4:ℝ) ≠ 0 := by norm_num
  rcases le_or_gt t (1/2) with l|l
  · have a : 0 ≤ 1-|1-4*t| := sub_nonneg.mpr (abs_le.mpr ⟨by linarith,by linarith [ht.1]⟩)
    rw [square_upper l,n,diagonal_norm,abs_of_nonneg a,add_sub_cancel]
    refine ⟨rfl,?_⟩
    simp only [squareRead,ite_eq_left ((sub_le_self _ a).trans (le_add_of_nonneg_right a))]
    rw [add_comm (_-_),diagonal_center,sub_sub_cancel,mul_div_cancel_left₀ _ f]
  have a : 0 < 1-|4*t-3| := sub_pos.mpr (abs_lt.mpr ⟨by linarith,by linarith [ht.2]⟩)
  rw [square_lower l.le,diagonal_norm,abs_of_nonneg a.le,add_sub_cancel]
  refine ⟨rfl,?_⟩
  simp only [squareRead,ite_eq_right ((sub_lt_self _ a).trans (lt_add_of_pos_right _ a)).not_ge]
  rw [diagonal_center,add_sub_cancel,mul_div_cancel_left₀ _ f]

theorem squareParam_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    squareParam t ∈ sphere (0 : ℝ × ℝ) 1 := by
  rw [mem_sphere,dist_zero_right]
  rcases h.2.eq_or_lt with rfl|m
  · rw [← squareParam_end]
    exact (square_on_Ico ⟨le_rfl,zero_lt_one⟩).1
  exact (square_on_Ico ⟨h.1,m⟩).1

theorem squareRead_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    squareRead (squareParam t) = t := (square_on_Ico ht).2

theorem squareParam_inj : InjOn squareParam (Ico (0 : ℝ) 1) :=
  fun _ hx _ hy h => (squareRead_left hx).symm.trans
    ((congrArg squareRead h).trans (squareRead_left hy))

theorem squareRead_right {p : ℝ × ℝ} (h : ‖p‖ = 1) :
    squareRead p ∈ Icc (0 : ℝ) 1 ∧ squareParam (squareRead p) = p := by
  obtain ⟨k,v,rfl⟩ := diagonal_coords p
  rw [diagonal_norm] at h
  obtain ⟨a,b,c,d⟩ := square_times ((le_add_of_nonneg_right (abs_nonneg v)).trans h.le)
  have hv : 1-|k| = |v| := sub_eq_iff_eq_add'.mpr h.symm
  simp only [squareRead,diagonal_center]
  rcases le_or_gt v 0 with n|n
  · rw [ite_eq_left ((add_le_of_nonpos_right n).trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right n)))]
    exact ⟨a,by rw [c,hv,abs_of_nonpos n,sub_neg_eq_add,← sub_eq_add_neg]⟩
  rw [ite_eq_right ((sub_lt_self _ n).trans (lt_add_of_pos_right _ n)).not_ge]
  exact ⟨b,by rw [d,hv,abs_of_pos n]⟩

theorem squareParam_surj (p : sphere (0 : ℝ × ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, squareParam t = p.val :=
  ⟨_,squareRead_right (by simpa only [mem_sphere,dist_zero_right] using p.property)⟩

def sqMap (s : AddCircle (1 : ℝ)) : sphere (0 : ℝ × ℝ) 1 :=
  ⟨AddCircle.liftIco 1 0 squareParam s, by
    obtain ⟨t,h,rfl⟩ := AddCircle.eq_coe_Ico s
    rw [AddCircle.liftIco_zero_coe_apply h]
    exact squareParam_mem ⟨h.1,h.2.le⟩⟩

theorem liftIcc_val {Y : Type*} {f : ℝ → Y} (e : f 0 = f 1)
    {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : AddCircle.liftIco 1 0 f t = f t := by
  rcases h.2.eq_or_lt with he|lt
  · subst t
    rw [show ((1 : ℝ) : T) = 0 from AddCircle.coe_period _,← e]
    exact AddCircle.liftIco_zero_coe_apply (f := f) (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  exact AddCircle.liftIco_zero_coe_apply (f := f) (show t ∈ Ico 0 1 from ⟨h.1,lt⟩)

theorem sqMap_val {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (sqMap t).val = squareParam t := liftIcc_val squareParam_end h

theorem sqMap_bijective : Function.Bijective sqMap := by
  constructor
  · intro s t eq
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico s
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico t
    have e := congrArg Subtype.val eq
    rw [sqMap_val ⟨hx.1,hx.2.le⟩,sqMap_val ⟨hy.1,hy.2.le⟩] at e
    rw [squareParam_inj hx hy e]
  · intro p
    obtain ⟨t,h,e⟩ := squareParam_surj p
    exact ⟨t,Subtype.ext ((sqMap_val h).trans e)⟩

def square : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℝ × ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective sqMap sqMap_bijective)
    (show Continuous sqMap from (AddCircle.liftIco_zero_continuous squareParam_end
      squareParam_cont.continuousOn).subtype_mk _)

theorem square_apply {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (square t).val = squareParam t := sqMap_val h

end
end WeakSakuma

end

section

namespace WeakSakuma
open Set Filter Topology OnePoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Puncture

def invAt (p x : E) := (dist x p)⁻¹ ^ 2 • (x - p) + p

theorem dist_invAt (p x : E) : dist (invAt p x) p = (dist x p)⁻¹ := by
  rcases eq_or_ne x p with rfl | ne
  · simp [invAt]
  rw [invAt,dist_add_self_left,norm_smul_of_nonneg (sq_nonneg _),← dist_eq_norm,
    sq,mul_assoc,inv_mul_cancel₀ (dist_ne_zero.mpr ne),mul_one]

theorem invAt_twice {p x : E} (ne : x ≠ p) : invAt p (invAt p x) = x := by
  have sub : invAt p x - p = (dist x p)⁻¹ ^ 2 • (x - p) := add_sub_cancel_right _ _
  rw [invAt,dist_invAt,inv_inv,sub,smul_smul,← mul_pow,
    mul_inv_cancel₀ (dist_ne_zero.mpr ne),one_pow,one_smul,sub_add_cancel]

open scoped Classical in
def swap (p : E) (z : OnePoint E) : OnePoint E :=
  z.elim (↑p) fun x => if x = p then ∞ else ↑(invAt p x)

theorem swap_self (p : E) : swap p p = ∞ := by simp [swap]

theorem swap_of_ne {p x : E} (h : x ≠ p) : swap p x = ↑(invAt p x) := by
  simp [swap,h]

theorem swap_twice (p : E) : Function.Involutive (swap p) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact swap_self p
  | coe x =>
    rcases eq_or_ne x p with rfl | ne
    · rw [swap_self]; rfl
    have n : invAt p x ≠ p := dist_ne_zero.mp (by
      rw [dist_invAt]
      exact inv_ne_zero (dist_ne_zero.mpr ne))
    rw [swap_of_ne ne,swap_of_ne n,invAt_twice ne]

theorem invAt_pole (p : E) : Tendsto (invAt p) (𝓝[≠] p) (cocompact E) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop p
  simp only [dist_invAt]
  have pos : Tendsto (dist · p) (𝓝[≠] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_iff_dist_tendsto_zero.mp (tendsto_nhdsWithin_of_tendsto_nhds
        (f := id) tendsto_id)
    · exact eventually_mem_nhdsWithin.mono fun x hx => dist_pos.mpr hx
  exact pos.inv_tendsto_nhdsGT_zero

theorem cont_finite (p : E) (x : E) : ContinuousAt (fun y : E => swap p y) x := by
  rcases eq_or_ne x p with rfl | ne
  · rw [← continuousWithinAt_compl_self,ContinuousWithinAt,swap_self]
    have limit := OnePoint.tendsto_coe_infty (X := E)
    rw [coclosedCompact_eq_cocompact] at limit
    apply (limit.comp (invAt_pole x)).congr'
    exact eventually_mem_nhdsWithin.mono fun _ h => (swap_of_ne h).symm
  have c : ContinuousAt (invAt p) x :=
    (((continuousAt_id.dist continuousAt_const).inv₀ (dist_ne_zero.mpr ne)).pow 2
      |>.smul (continuousAt_id.sub continuousAt_const)).add continuousAt_const
  apply (OnePoint.continuous_coe.continuousAt.comp c).congr_of_eventuallyEq
  exact (eventually_ne_nhds ne).mono fun _ h => swap_of_ne h

variable [FiniteDimensional ℝ E]

theorem cont (p : E) : Continuous (swap p) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  refine ⟨?_,continuous_iff_continuousAt.mpr (cont_finite p)⟩
  have limit : Tendsto (invAt p) (cocompact E) (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_invAt]
    exact (tendsto_dist_right_cocompact_atTop p).inv_tendsto_atTop
  apply (OnePoint.continuous_coe.continuousAt.tendsto.comp limit).congr'
  have h : ∀ᶠ x in cocompact E, x ≠ p := (isCompact_singleton (x := p)).compl_mem_cocompact
  exact h.mono fun x hx => (swap_of_ne hx).symm

def involution (p : E) : OnePoint E ≃ₜ OnePoint E where
  toFun := swap p
  invFun := swap p
  left_inv := swap_twice p
  right_inv := swap_twice p
  continuous_toFun := cont p
  continuous_invFun := cont p

end Puncture

open Puncture in

def puncture [FiniteDimensional ℝ E] (p : E) :
    ↥({(p : OnePoint E)}ᶜ : Set (OnePoint E)) ≃ₜ E := by
  let h := involution p
  have eq : h p = ∞ := swap_self p
  refine (h.subtype (q := fun z => z ∈ range (@OnePoint.some E)) ?_).trans
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm
  intro z
  rw [← OnePoint.compl_infty,← eq]
  exact not_congr h.injective.eq_iff.symm

end
end WeakSakuma

end

section

namespace WeakSakuma.Radial
open Set Function Topology
noncomputable section

abbrev Domain := AddCircle (1 : ℝ) × (ℝ × ℝ)
def Tube : Set Domain := {p | ‖p.2‖ ≤ 1}
def OpenTube : Set Domain := {p | ‖p.2‖ < 1}

variable {X : Type*}

def core (F : Domain → X) : Set X := F '' {p | p.2 = 0}
def exterior (F : Domain → X) : Set X := (F '' OpenTube)ᶜ

theorem compact_tube : IsCompact Tube := by
  have eq : Tube = (univ : Set (AddCircle (1 : ℝ))) ×ˢ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    ext p
    simp [Tube, Metric.mem_closedBall]
  rw [eq]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem mem_exterior {F : Domain → X} (hi : Set.InjOn F Tube)
    {p : Domain} (unit : ‖p.2‖ = 1) : F p ∈ exterior F := by
  rintro ⟨q,hq,eq⟩
  change ‖q.2‖ < 1 at hq
  exact hq.ne (by rw [hi hq.le unit.le eq, unit])

theorem exterior_subset (F : Domain → X) : exterior F ⊆ (core F)ᶜ := by
  rintro x hx ⟨p,hp,rfl⟩
  change p.2 = 0 at hp
  exact hx ⟨p,by simp [OpenTube,hp],rfl⟩

end
end WeakSakuma.Radial

end

section

namespace WeakSakuma
open Set Topology
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

abbrev StandardDisk := ↥(Metric.closedBall (0 : ℂ) 1)

def angleMap : 𝕋₁ ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def diskPoint (p : 𝕋₁ × I) : StandardDisk :=
  ⟨(1-p.2.val) • (angleMap p.1 : ℂ), by
    rw [Metric.mem_closedBall,dist_zero_right,
      norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),Circle.norm_coe,mul_one]
    exact sub_le_self _ p.2.property.1⟩

def diskBoundary (s : 𝕋₁) := diskPoint (s,0)

@[simp] theorem diskBoundary_coe (s : 𝕋₁) :
    (diskBoundary s).val = (AddCircle.homeomorphCircle one_ne_zero s : ℂ) := by
  simp [diskBoundary,diskPoint,angleMap]

@[simp] theorem diskPoint_norm (p : 𝕋₁ × I) : ‖(diskPoint p).val‖ = 1-p.2.val :=
  (norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2) (angleMap p.1 : ℂ)).trans
    (by rw [Circle.norm_coe,mul_one])

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : 𝕋₁ ≃ₜ ↥(Metric.sphere (0 : E) 1))

def radiusPoint (p : 𝕋₁ × I) : ↥(Metric.closedBall (0 : E) 1) :=
  ⟨(1-p.2.val) • (a p.1).val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),
      mem_sphere_zero_iff_norm.mp (a p.1).property,mul_one]
    exact sub_le_self _ p.2.property.1⟩

theorem radius_spans :
    IsSpanningDisk (fun s => radiusPoint a (s,0)) (radiusPoint a) := by
  refine ⟨((continuous_const.sub continuous_snd.subtype_val).smul
    (a.continuous.comp continuous_fst).subtype_val).subtype_mk _,fun _ => rfl,?_⟩
  have norm (p : 𝕋₁ × I) : ‖(radiusPoint a p).val‖ = 1-p.2.val := by
    rw [radiusPoint,Subtype.coe_mk,norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),
      mem_sphere_zero_iff_norm.mp (a p.1).property,mul_one]
  intro p q
  constructor
  · intro e
    have same : p.2 = q.2 :=
      Subtype.ext (sub_right_injective ((norm p).symm.trans (by rw [e,norm])))
    by_cases h : q.2 = 1
    · exact Or.inr ⟨same.trans h,h⟩
    have nz : 1 - q.2.val ≠ 0 := sub_ne_zero.mpr (fun b => h (Subtype.ext b.symm))
    have v := congrArg Subtype.val e
    change (1-p.2.val) • (a p.1).val = (1-q.2.val) • (a q.1).val at v
    rw [same] at v
    exact Or.inl (Prod.ext (a.injective (Subtype.ext (smul_right_injective E nz v))) same)
  rintro (rfl|⟨hp,hq⟩)
  · rfl
  exact Subtype.ext (by simp [radiusPoint,hp,hq])

theorem radius_surjective : Function.Surjective (radiusPoint a) := by
  intro z
  by_cases e : z.val = 0
  · exact ⟨(0,1),Subtype.ext (by simp [radiusPoint,e])⟩
  have nz := norm_ne_zero_iff.mpr e
  have le : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  let u : ↥(Metric.sphere (0 : E) 1) := ⟨‖z.val‖⁻¹ • z.val,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ nz]⟩
  let r : I := ⟨1-‖z.val‖,sub_nonneg.mpr le,sub_le_self _ (norm_nonneg _)⟩
  refine ⟨(a.symm u,r),Subtype.ext ?_⟩
  change (1-(1-‖z.val‖)) • (a (a.symm u)).val = z.val
  rw [a.apply_symm_apply,sub_sub_cancel]
  exact smul_inv_smul₀ nz z.val

end

theorem diskPoint_spans : IsSpanningDisk diskBoundary diskPoint :=
  radius_spans (E := ℂ) angleMap

theorem diskPoint_surjective : Function.Surjective diskPoint :=
  radius_surjective (E := ℂ) angleMap

theorem embed_image {A B X : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace X] [T2Space X]
    (p : C(A,B)) (g : C(A,X)) (sur : Function.Surjective p)
    (eq : ∀ x y, p x = p y ↔ g x = g y) :
    ∃ f : B → X, IsClosedEmbedding f ∧ ∀ x, f (p x) = g x := by
  have q : IsQuotientMap p := IsQuotientMap.of_surjective_continuous sur p.continuous
  have h : Function.FactorsThrough g p := fun x y => (eq x y).mp
  let f := q.lift g h
  have e (x) : f (p x) = g x := DFunLike.congr_fun (q.lift_comp g h) x
  refine ⟨f,f.continuous.isClosedEmbedding ?_,e⟩
  intro x y w
  obtain ⟨s,rfl⟩ := sur x
  obtain ⟨t,rfl⟩ := sur y
  exact (eq s t).mpr ((e s).symm.trans (w.trans (e t)))

theorem IsSpanningDisk.standard_disk {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : 𝕋₁ → X} {D : 𝕋₁ × I → X} (hd : IsSpanningDisk C D) :
    ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ ∀ p, f (diskPoint p) = D p :=
  embed_image ⟨diskPoint,diskPoint_spans.1⟩ ⟨D,hd.1⟩ diskPoint_surjective
    (fun p q => (diskPoint_spans.2.2 p q).trans (hd.2.2 p q).symm)

theorem radial_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : 𝕋₁ ≃ₜ ↥(Metric.sphere (0 : E) 1)) :
    ∃ e : StandardDisk ≃ₜ ↥(Metric.closedBall (0 : E) 1),
      ∀ p, e (diskPoint p) = radiusPoint a p := by
  obtain ⟨f,ef,hf⟩ := (radius_spans a).standard_disk
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨p,rfl⟩ := radius_surjective a z
    exact ⟨_,hf p⟩
  let e := Equiv.ofBijective f ⟨ef.injective,surj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ef.continuous,hf⟩

end
end WeakSakuma

end

section

namespace WeakSakuma.Tower
open Set Function Topology unitInterval
noncomputable section

variable {D : Type*} [TopologicalSpace D] {A B : Stage D}

def imageStage (A : Stage D) : Stage D where
  X := range A.f
  f := rangeFactorization A.f
  cf := A.cf.rangeFactorization

def Full (A : Stage D) : Prop := Surjective A.f

theorem imageStage_full (A : Stage D) : Full (imageStage A) :=
  rangeFactorization_surjective

theorem Full.compact [CompactSpace D] (h : Full A) : CompactSpace A.X :=
  ⟨(range_eq_univ.mpr h) ▸ (isCompact_range A.cf)⟩

end
end WeakSakuma.Tower

end

section

namespace WeakSakuma
open Set Topology Terminal
noncomputable section

variable {X ι : Type} [TopologicalSpace X]

namespace Terminal
variable {I : Type}

def CoversExact (U : I → Set X) : Prop :=
  ∀ k : I → I → Bit, (∀ i, k i i = 0) →
    (∀ i j l, (U i ∩ U j ∩ U l).Nonempty → k i j + k j l = k i l) →
    ∃ b : I → Bit, ∀ i j, (U i ∩ U j).Nonempty → b i + b j = k i j

end Terminal

namespace BitCover

local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩

variable (Z : FiberBundleCore ι X Bit)

theorem haus [T2Space X] : T2Space Z.TotalSpace := by
  have cover : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  constructor
  intro x y ne
  by_cases h : Z.proj x = Z.proj y
  · exact cover.isSeparatedMap x y h ne
  obtain ⟨U,V,u,v,hx,hy,d⟩ := t2_separation h
  exact ⟨_,_,u.preimage cover.continuous,v.preimage cover.continuous,hx,hy,
    disjoint_left.mpr (fun _ h₁ h₂ => disjoint_left.mp d h₁ h₂)⟩

theorem two (x : X) :
    ∃ u v, u ≠ v ∧ Z.proj u = x ∧ Z.proj v = x ∧ ∀ y, Z.proj y = x → y = u ∨ y = v := by
  refine ⟨⟨x,(0 : Bit)⟩,⟨x,(1 : Bit)⟩,?_,rfl,rfl,?_⟩
  · intro h
    exact zero_ne_one (α := Bit) (Bundle.TotalSpace.mk_inj (F := Bit) (E := Z.Fiber) (b := x) |>.mp h)
  rintro ⟨y,b⟩ rfl
  have bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  exact (bits b).imp Bundle.TotalSpace.mk_inj.mpr Bundle.TotalSpace.mk_inj.mpr

theorem split [T2Space X] [ConnectedSpace X]
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) :
    ∃ S : Set Z.TotalSpace, IsClopen S ∧ S.Nonempty ∧ Sᶜ.Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  suffices h : ¬ PreconnectedSpace Z.TotalSpace by
    rw [preconnectedSpace_iff_clopen] at h
    push Not at h
    obtain ⟨s,hs,np,nc⟩ := h
    exact ⟨s,hs,np,Set.nonempty_compl.mpr nc⟩
  intro h
  letI : ConnectedSpace Z.TotalSpace := ⟨⟨⟨x,(0 : Bit)⟩⟩⟩
  letI : T2Space Z.TotalSpace := haus Z
  let p : Tower.ConnectedCover X :=
    { E := Z.TotalSpace
      q := Z.proj
      cov := FiberBundle.isCoveringMap
      onto := fun y => ⟨⟨y,(0 : Bit)⟩,rfl⟩
      multi := by
        obtain ⟨u,v,ne,hu,hv,_⟩ := two Z x
        exact fun inj => ne (inj (hu.trans hv.symm)) }
  exact stop p (two Z)

open Filter

theorem projects [ConnectedSpace X] {S : Set Z.TotalSpace} (cl : IsClopen S) (pos : S.Nonempty) :
    ∀ x, ∃ u ∈ S, Z.proj u = x := by
  suffices h : IsClosed (Z.proj '' S) by
    have eq := IsClopen.eq_univ ⟨h,Z.isOpenMap_proj S cl.isOpen⟩ (pos.image _)
    exact fun x => show x ∈ Z.proj '' S from eq.symm ▸ mem_univ x
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let i := Z.indexAt x
  have base := Z.isOpen_baseSet i |>.mem_nhds (Z.mem_baseSet_at x)
  have outside : ∀ᶠ y in 𝓝 x, ∀ b : Bit, (Z.localTriv i).toOpenPartialHomeomorph.symm (y,b) ∉ S := by
    apply Filter.eventually_all.mpr
    intro b
    have c := (Z.localTriv i).toOpenPartialHomeomorph.symm.continuousAt
      ((Z.mem_localTriv_target i (x,b)).mpr (Z.mem_baseSet_at _))
    have near := c.comp (f := fun y : X => (y,b)) (x := x)
      (continuous_id.prodMk continuous_const).continuousAt
    exact near (cl.isClosed.isOpen_compl.mem_nhds fun h => hx ⟨_,h,rfl⟩)
  filter_upwards [base,outside] with y hy h
  rintro ⟨⟨y,b⟩,hb,rfl⟩
  have e := (Z.localTriv i).toOpenPartialHomeomorph.left_inv
    ((Z.mem_localTriv_source i ⟨y,b⟩).mpr hy)
  exact h ((Z.localTriv i ⟨y,b⟩).2) (e.symm ▸ hb)

theorem has_section [T2Space X] [ConnectedSpace X]
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) :
    ∃ s : X → Z.TotalSpace, Continuous s ∧ ∀ x, Z.proj (s x) = x := by
  obtain ⟨S,cl,pos,neg⟩ := split Z stop
  choose s hs sec using projects Z cl pos
  have unique {x} {y : Z.TotalSpace} (h : y ∈ S) (e : Z.proj y = x) : s x = y := by
    obtain ⟨z,hz,ez⟩ := projects Z cl.compl neg x
    obtain ⟨u,v,_,_,_,alt⟩ := two Z x
    rcases alt z ez with rfl|rfl
    · exact ((alt _ (sec x)).resolve_left (fun a => hz (a ▸ hs x))).trans
        ((alt _ e).resolve_left (fun a => hz (a ▸ h))).symm
    exact ((alt _ (sec x)).resolve_right (fun a => hz (a ▸ hs x))).trans
      ((alt _ e).resolve_right (fun a => hz (a ▸ h))).symm
  refine ⟨s,continuous_def.mpr ?_,sec⟩
  intro U op
  have eq : s ⁻¹' U = Z.proj '' (S ∩ U) := by
    ext x
    exact ⟨fun h => ⟨s x,⟨hs x,h⟩,sec x⟩,fun ⟨y,⟨hy,hu⟩,e⟩ =>
      show s x ∈ U from (unique hy e).symm ▸ hu⟩
  rw [eq]
  exact Z.isOpenMap_proj _ (cl.isOpen.inter op)

theorem exact_on {Y : Type} [TopologicalSpace Y]
    (sections : ∀ Z : FiberBundleCore ι Y Bit,
      ∃ s : Y → Z.TotalSpace, Continuous s ∧ ∀ y, Z.proj (s y) = y)
    (e : Y → X) (U : ι → Set X) (V : ι → Set Y)
    (op : ∀ i, IsOpen (e ⁻¹' U i)) (cover : ∀ y, ∃ i, e y ∈ U i)
    (sub : ∀ i, V i ⊆ e ⁻¹' U i) (conn : ∀ i, IsPreconnected (V i))
    (meets : ∀ i j, (U i ∩ U j).Nonempty → (V i ∩ V j).Nonempty) :
    CoversExact U := by
  intro k diag cycle
  choose idx mem using cover
  let Z : FiberBundleCore ι Y Bit :=
    { baseSet := fun i => e ⁻¹' U i
      isOpen_baseSet := op
      indexAt := idx
      mem_baseSet_at := mem
      coordChange := fun i j _ v => v + k i j
      coordChange_self := fun i _ _ v => by rw [diag i,add_zero]
      continuousOn_coordChange := fun i j =>
        ((continuous_of_discreteTopology (f := fun v : Bit => v + k i j)).comp
          continuous_snd).continuousOn
      coordChange_comp := fun i j l y hy v => by rw [add_assoc,cycle i j l ⟨e y,hy⟩] }
  obtain ⟨s,cs,sec⟩ := sections Z
  let label (i : ι) (y : Y) := (Z.localTriv i (s y)).2
  have c (i : ι) : ContinuousOn (label i) (V i) := by
    apply ContinuousOn.snd
    refine (Z.localTriv i).toOpenPartialHomeomorph.continuousOn.comp cs.continuousOn ?_
    intro y hy
    apply (Z.mem_localTriv_source i _).mpr
    change Z.proj (s y) ∈ e ⁻¹' U i
    rw [sec]
    exact sub i hy
  have choose_label (i : ι) : ∃ b : Bit, ∀ y ∈ V i, label i y = b := by
    rcases (V i).eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact ⟨0,by simp [h]⟩
    exact ⟨label i x,fun y hy => (conn i).constant (c i) hy hx⟩
  choose b hb using choose_label
  refine ⟨b,fun i j meet => ?_⟩
  obtain ⟨y,hi,hj⟩ := meets i j meet
  have h : (s y).proj ∈ Z.baseSet i ∩ Z.baseSet j := by
    change Z.proj (s y) ∈ e ⁻¹' U i ∩ e ⁻¹' U j
    rw [sec]
    exact ⟨sub i hi,sub j hj⟩
  have eq : label i y + k i j = label j y := Z.coordChange_comp _ i j (s y).proj
    ⟨⟨Z.mem_baseSet_at _,h.1⟩,h.2⟩ (s y).snd
  rw [← hb _ _ hi,← hb _ _ hj,← eq,← add_assoc,ZModModule.add_self,zero_add]

end BitCover

end
end WeakSakuma

end

section

namespace WeakSakuma.Terminal
noncomputable section

variable {X : Type} {I : Type}

namespace Skeleton
variable (S : Skeleton) (U : Fin S.v → Set X)

structure Nerve : Prop where
  distinct : ∀ e, S.left e ≠ S.right e
  unique : ∀ {a b u v}, S.Ends a u v → S.Ends b u v → a = b
  pairs : ∀ u v, (U u ∩ U v).Nonempty ↔ u = v ∨ ∃ a, S.Ends a u v
  triples : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → (U u ∩ U v ∩ U w).Nonempty →
    ∃ a b c t, S.Ends a u v ∧ S.Ends b v w ∧ S.Ends c u w ∧
      [a,b,c].Perm [S.i t,S.j t,S.k t]

def transition (x : Vec S.e) (u v : Fin S.v) : Bit := by
  classical
  exact if h : ∃ e, S.Ends e u v then x h.choose else 0

theorem transition_edge (h : S.Nerve U) (x : Vec S.e) {e u v} (he : S.Ends e u v) :
    S.transition x u v = x e := by
  have yes : ∃ a, S.Ends a u v := ⟨e, he⟩
  rw [transition,dif_pos yes,h.unique yes.choose_spec he]

theorem transition_diag (h : S.Nerve U) (x : Vec S.e) (u) :
    S.transition x u u = 0 := by
  have no : ¬ ∃ a, S.Ends a u u := by
    rintro ⟨a, ⟨l,r⟩ | ⟨l,r⟩⟩ <;> exact h.distinct a (l.trans r.symm)
  rw [transition,dif_neg no]

theorem transition_symm (h : S.Nerve U) (x : Vec S.e) (u v)
    (meet : (U u ∩ U v).Nonempty) :
    S.transition x u v = S.transition x v u := by
  rcases (h.pairs u v).mp meet with rfl|⟨e,ends⟩
  · rfl
  have rev : S.Ends e v u := ends.symm
  rw [S.transition_edge U h x ends,S.transition_edge U h x rev]

theorem transition_triangle (h : S.Nerve U) {x : Vec S.e}
    (cocycle : ∀ t, x (S.i t) + x (S.j t) + x (S.k t) = 0)
    (u v w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    S.transition x u v + S.transition x v w = S.transition x u w := by
  by_cases uv : u = v
  · subst v
    rw [S.transition_diag U h, zero_add]
  by_cases vw : v = w
  · subst w
    rw [S.transition_diag U h, add_zero]
  by_cases uw : u = w
  · subst w
    obtain ⟨p,hp,_⟩ := meet
    rw [S.transition_symm U h x u v ⟨p,hp⟩, ZModModule.add_self, S.transition_diag U h]
  obtain ⟨a,b,c,t,ab,bc,ac,perm⟩ := h.triples u v w uv vw uw meet
  rw [S.transition_edge U h x ab, S.transition_edge U h x bc, S.transition_edge U h x ac]
  have eq : x a + x b + x c = x (S.i t) + x (S.j t) + x (S.k t) := by
    simpa [add_assoc] using (perm.map x).sum_eq
  exact (eq_neg_of_add_eq_zero_left (eq.trans (cocycle t))).trans (ZMod.neg_eq_self_mod_two _)

theorem nerve_exact (h : S.Nerve U) (exactness : CoversExact U) : S.AllExact := by
  intro x cocycle
  obtain ⟨b,labels⟩ := exactness (S.transition x) (S.transition_diag U h x)
    (S.transition_triangle U h cocycle)
  refine ⟨b,?_⟩
  intro e
  have ends : S.Ends e (S.left e) (S.right e) := Or.inl ⟨rfl,rfl⟩
  have overlap := (h.pairs _ _).mpr (Or.inr ⟨e,ends⟩)
  exact (labels _ _ overlap).trans (S.transition_edge U h x ends)

end Skeleton

end
end WeakSakuma.Terminal

end

section

namespace WeakSakuma
open unitInterval

theorem circle_lift_integer {a : I → ℝ}
    (e : (a 1 : AddCircle (1 : ℝ)) = (a 0 : AddCircle (1 : ℝ))) :
    ∃ n : ℤ, a 1 = a 0 + n := by
  have hz : ((a 1 - a 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, e, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  rw [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, sub_eq_iff_eq_add'.mp hn.symm⟩

theorem circle_lift_delta {a b : I → ℝ} (ca : Continuous a) (cb : Continuous b)
    (e : ∀ t, (a t : AddCircle (1 : ℝ)) = (b t : AddCircle (1 : ℝ))) :
    a 1 - a 0 = b 1 - b 0 := by
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  refine (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
    (g := fun t => a t - b t) (ca.sub cb) ?_ 1 0
  intro s t
  rw [AddCircle.coe_sub, AddCircle.coe_sub, e s, e t, sub_self, sub_self]

theorem real_lift {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    (g : X → T) (cg : Continuous g) :
    ∃ a : X → ℝ, Continuous a ∧ ∀ x, modOne (a x) = g x :=
  Tower.contractible_lift (AddCircle.isCoveringMap_coe (1:ℝ))
    QuotientAddGroup.mk_surjective g cg

scoped instance interval_contractible : ContractibleSpace I :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩

theorem circle_lift (u : I → AddCircle (1 : ℝ)) (c : Continuous u) (e : u 1 = u 0) :
    ∃ (a : I → ℝ) (n : ℤ), Continuous a ∧
      (∀ t, (a t : AddCircle (1 : ℝ)) = u t) ∧ a 1 = a 0 + n := by
  obtain ⟨a, ca, ha⟩ := real_lift u c
  obtain ⟨n, hn⟩ := circle_lift_integer (a := a) ((ha 1).trans (e.trans (ha 0).symm))
  exact ⟨a, n, ca, ha, hn⟩

end WeakSakuma

end

section

namespace WeakSakuma
open Set Topology
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fills_disk {X : Type*} [TopologicalSpace X] {u : I → X}
    (a : T ≃ₜ ↥(Metric.sphere (0 : E) 1)) :
    Fills u ↔ ∃ G : C(↥(Metric.closedBall (0 : E) 1),X),
      ∀ t : I, G (radiusPoint a (modOne t.val,0)) = u t := by
  let P : C(I × I, ↥(Metric.closedBall (0 : E) 1)) :=
    ⟨fun z => radiusPoint a (modOne z.2.val,z.1),
     (radius_spans a).1.comp ((modOne_cont.comp continuous_snd.subtype_val).prodMk continuous_fst)⟩
  constructor
  · rintro ⟨H,c,z,o,e⟩
    have onto : Function.Surjective P := by
      intro x
      obtain ⟨⟨s,r⟩,rfl⟩ := radius_surjective a x
      obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico s
      exact ⟨(r,⟨t,ht.1,ht.2.le⟩),rfl⟩
    have q : IsQuotientMap P := IsQuotientMap.of_surjective_continuous onto P.continuous
    let B : C(I × I,X) := ⟨H,c⟩
    have fact : Function.FactorsThrough B P := by
      rintro ⟨s,t⟩ ⟨r,v⟩ h
      rcases ((radius_spans a).2.2 (modOne t.val,s) (modOne v.val,r)).mp h with h | ⟨hs,hr⟩
      · obtain ⟨eq,rfl⟩ := Prod.mk.inj h
        let f (x : ℝ) := H (s,projIcc 0 1 zero_le_one x)
        have ends : f 0 = f 1 := by simpa [f] using e s
        have at_t (b : I) : AddCircle.liftIco 1 0 f (modOne b.val) = H (s,b) := by
          rw [modOne,liftIcc_val ends b.property]
          unfold f
          rw [projIcc_of_mem _ b.property]
        exact (at_t t).symm.trans ((congrArg (AddCircle.liftIco 1 0 f) eq).trans (at_t v))
      · change s = 1 at hs
        change r = 1 at hr
        subst s r
        exact (o t).trans (o v).symm
    exact ⟨q.lift B fact,fun t => (DFunLike.congr_fun (q.lift_comp B fact) (0,t)).trans (z t)⟩
  · rintro ⟨G,bd⟩
    refine ⟨G ∘ P,G.continuous.comp P.continuous,bd,fun t => congrArg G ?_,fun s => congrArg G ?_⟩
    · exact ((radius_spans a).2.2 _ _).mpr (Or.inr ⟨rfl,rfl⟩)
    · exact congrArg (fun y => radiusPoint a (y,s))
        (modOne_zero.trans (AddCircle.coe_period _).symm)

theorem segment_near (x y : E) (t : I) :
    dist (x + (1 - t.val) • (y - x)) x ≤ dist y x := by
  rw [add_comm,dist_add_self_left,norm_smul_of_nonneg (sub_nonneg.mpr t.property.2),← dist_eq_norm]
  exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ t.property.1)

theorem Fills.avoid_point (dim : 3 ≤ Module.finrank ℝ E)
    {U : Set E} (openU : IsOpen U) {f : I → U} (h : Fills f)
    (p : E) (miss : ∀ t, (f t).val ≠ p) :
    Fills (fun t => (⟨(f t).val, (f t).property, miss t⟩ : ↥(U \ {p}))) := by
  let B := Metric.closedBall (0 : ℝ × ℝ) 1
  obtain ⟨G,bd⟩ := (fills_disk square).mp h
  let y (x : ↥B) := (G x).val
  have cy : Continuous y := G.continuous.subtype_val
  obtain ⟨r,hr,safe⟩ := (isCompact_range cy).exists_thickening_subset_open openU
    (range_subset_iff.mpr fun x => (G x).property)
  have c : Continuous f := by
    obtain ⟨H,c,z,_,_⟩ := h
    rw [← funext z]
    exact c.comp (continuous_const.prodMk continuous_id)
  have k := (isCompact_range c.subtype_val).isClosed
  have m : p ∉ range (fun t => (f t).val) := by rintro ⟨t,e⟩; exact miss t e
  obtain ⟨s,hs,clear⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.isOpen_compl.mem_nhds m)

  obtain ⟨w,z,o,b⟩ := exists_continuous_zero_one_of_isClosed k Metric.isClosed_closedBall
    (disjoint_left.mpr (fun _ i j => clear j i))
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos ((by decide : 0 < 3).trans_le dim)
  obtain ⟨A,ca,_,rank,ap⟩ := Tame.plane_finite_approx ((by decide : 2 ≤ 3).trans dim)
    (isCompact_closedBall (0 : ℝ × ℝ) 1)
    (⟨fun x => y x - p,cy.sub continuous_const⟩ : C(↥B,E)) (lt_min hr hs)
  let V (x : ↥B) := y x + w (y x) • (A x.val - (y x - p))
  have cv : Continuous V := cy.add ((w.continuous.comp cy).smul
    ((ca.comp continuous_subtype_val).sub (cy.sub continuous_const)))
  have mem (x : ↥B) : V x ∈ U \ {p} := by
    have l : dist (V x) (y x) < min r s := by
      dsimp only [V]
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (b _).1,← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg (b _).2).trans_lt (ap x)
    refine ⟨safe (Metric.mem_thickening_iff.mpr ⟨_,mem_range_self x,(lt_min_iff.mp l).1⟩),?_⟩
    intro e
    have near : y x ∈ Metric.closedBall p s :=
      (dist_comm (y x) p).trans_le ((show V x = p from e) ▸ (lt_min_iff.mp l).2.le)
    have a : w (y x) = 1 := o near
    change V x = p at e
    dsimp only [V] at e
    rw [a,one_smul,sub_sub_eq_add_sub,add_sub_cancel,add_eq_right] at e
    exact (show 2 < Module.finrank ℝ E from dim).ne' (rank _ e)
  refine (fills_disk square).mpr ⟨⟨fun x => ⟨_,mem x⟩,cv.subtype_mk _⟩,fun t => Subtype.ext ?_⟩
  change V (radiusPoint square (modOne t.val,0)) = (f t).val
  have a : w (f t).val = 0 := z (mem_range_self t)
  simp only [V,y,bd,a,zero_smul,add_zero]

end WeakSakuma

end

section

namespace WeakSakuma
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f : Tor → X}

theorem fill_standard (cf : Continuous f) {a b : I → ℝ} {n m : ℤ}
    (ca : Continuous a) (cb : Continuous b)
    (na : a 1 = a 0 + n) (mb : b 1 = b 0 + m) (h : Fills (f ∘ liftPair a b)) :
    Fills (f ∘ torusLoop n m) := by
  apply h.of_homotopy (fun z => f (modOne (interp a n z),modOne (interp b m z)))
  · exact cf.comp ((modOne_cont.comp (interp_cont ca n)).prodMk
      (modOne_cont.comp (interp_cont cb m)))
  · intro t
    simp [interp,liftPair]
  · intro t
    simp [interp,torusLoop]
  · intro s
    rw [interp_closed na s,interp_closed mb s]

theorem fill_constant (x : X) : Fills (fun _ : I => x) :=
  ⟨fun _ => x,continuous_const,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem fill_concat {x : X} {p q : Path x x} (hp : Fills p) (hq : Fills q) :
    Fills (p.trans q) := by
  have both := ((fills_iff p).mp hp).hcomp ((fills_iff q).mp hq)
  rw [Path.refl_trans_refl] at both
  exact (fills_iff _).mpr both

theorem fill_sum (cf : Continuous f) {n m k l : ℤ}
    (h : Fills (f ∘ torusLoop n m)) (g : Fills (f ∘ torusLoop k l)) :
    Fills (f ∘ torusLoop (n+k) (m+l)) := by
  have both := fill_concat (p := canonical cf n m) (q := canonical cf k l) h g
  rw [canonical_concat] at both
  exact fill_standard cf (brokenSeg_cont n k) (brokenSeg_cont m l)
    (brokenSeg_diff n k) (brokenSeg_diff m l) both

theorem fill_list (cf : Continuous f) (ns : List ℤ)
    (h : ∀ n ∈ ns, ∃ m, Fills (f ∘ torusLoop n m)) :
    ∃ m, Fills (f ∘ torusLoop ns.sum m) := by
  induction ns with
  | nil =>
    refine ⟨0,?_⟩
    have eq : (f ∘ torusLoop ([] : List ℤ).sum 0) = fun _ => f (0,0) := by
      funext t
      simp [torusLoop]
    rw [eq]
    exact fill_constant _
  | cons a ns ih =>
    obtain ⟨m,hm⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l,hl⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    exact ⟨m+l, by rw [List.sum_cons]; exact fill_sum cf hm hl⟩

end
end WeakSakuma

end

section

namespace WeakSakuma.Radial
open Set Function Topology
open scoped unitInterval
noncomputable section

def DoubleTube : Set Domain := {p | ‖p.2‖ ≤ 2}
def OpenDouble : Set Domain := {p | ‖p.2‖ < 2}

variable {X : Type*}

theorem compact_double : IsCompact DoubleTube := by
  have eq : DoubleTube = (univ : Set (AddCircle (1 : ℝ))) ×ˢ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    ext p
    simp [DoubleTube, Metric.mem_closedBall]
  rw [eq]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem unit_inj (F : Domain → X) (hi : Set.InjOn F DoubleTube) : Set.InjOn F Tube :=
  hi.mono (fun _ h => (show ‖_‖ ≤ (1 : ℝ) from h).trans one_lt_two.le)

theorem unit_open [TopologicalSpace X] [T2Space X] (F : Domain → X)
    (hc : Continuous F) (hi : Set.InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) :
    IsOpen (F '' OpenTube) := by
  let S := DoubleTube ∩ {p : Domain | 1 ≤ ‖p.2‖}
  have cs : IsCompact S :=
    compact_double.inter_right (isClosed_le continuous_const continuous_snd.norm)
  have eq : F '' OpenTube = (F '' OpenDouble) ∩ (F '' S)ᶜ := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hp2 := (show ‖p.2‖ < 1 from hp).trans one_lt_two
      refine ⟨⟨p,hp2,rfl⟩,?_⟩
      rintro ⟨q,⟨hq,hq1⟩,e⟩
      exact (not_le.mpr (show ‖p.2‖ < 1 from hp))
        (by rw [← hi hq hp2.le e]; exact hq1)
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,show ‖p.2‖ < 1 from lt_of_not_ge fun le => h ⟨p,⟨(show ‖p.2‖ < 2 from hp).le,le⟩,rfl⟩,rfl⟩
  rw [eq]
  exact ho.inter (cs.image hc).isClosed.isOpen_compl

def inflate (t : I) (p : Domain) : Domain :=
  (p.1,(max (1 + t.val) ‖p.2‖ / ‖p.2‖) • p.2)

variable [TopologicalSpace X] [T2Space X]

theorem radial_motion (F : Domain → X) (hc : Continuous F) (hi : Set.InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    ∃ r : ↥((core F)ᶜ) → exterior F, Continuous r ∧
      (∀ x p, x.val = F p → p ∈ Tube → (r x).val = F (p.1,‖p.2‖⁻¹ • p.2)) ∧
      ∃ H : I × exterior F → X, Continuous H ∧ (∀ x, H (0,x) = x.val) ∧
        ∀ t : I, 0 < t.val → ∀ x, H (t,x) ∉ F '' Tube := by
  classical
  letI : CompactSpace DoubleTube := isCompact_iff_compactSpace.mp compact_double
  letI : Nonempty DoubleTube := ⟨⟨(0,0), by simp [DoubleTube]⟩⟩
  let G : DoubleTube → X := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := hc.comp continuous_subtype_val
  have emb := cg.isClosedEmbedding inj
  let j : I × ↥((core F)ᶜ) → X := fun x => x.2.val
  have cj : Continuous j := continuous_snd.subtype_val
  let U := j ⁻¹' (F '' DoubleTube)
  let E := j ⁻¹' (F '' OpenDouble)ᶜ
  have cu : IsClosed U := (compact_double.image hc).isClosed.preimage cj
  have ce : IsClosed E := ho.isClosed_compl.preimage cj
  have cover : U ∪ E = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : j x ∈ F '' OpenDouble
    · obtain ⟨p,hp,eq⟩ := hx
      exact Or.inl ⟨p,(show ‖p.2‖ < 2 from hp).le,eq⟩
    exact Or.inr hx
  let g : I × ↥((core F)ᶜ) → DoubleTube := fun x => invFun G (j x)
  have back (x : I × ↥((core F)ᶜ)) (hx : x ∈ U) : G (g x) = j x := by
    obtain ⟨p,hp,eq⟩ := hx
    have ep : G ⟨p,hp⟩ = j x := eq
    change G (invFun G (j x)) = j x
    rw [← ep, leftInverse_invFun inj _]
  have cginv : ContinuousOn g U := by
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact cj.continuousOn.congr (fun x hx => back x hx)
  let f : I × ↥((core F)ᶜ) → Domain := fun x => (g x).val
  have cf : ContinuousOn f U := continuous_subtype_val.comp_continuousOn cginv
  have pos (x) (hx : x ∈ U) : 0 < ‖(f x).2‖ :=
    norm_pos_iff.mpr (fun zero => x.2.property ⟨f x,zero,back x hx⟩)
  have high (x) : ‖(f x).2‖ ≤ 2 := (g x).property
  have cp : ContinuousOn (fun x => F (inflate x.1 (f x))) U := by
    apply hc.comp_continuousOn
    have ct : ContinuousOn (fun x : I × ↥((core F)ᶜ) => 1 + x.1.val) U := by fun_prop
    exact cf.fst.prodMk (((ct.sup cf.snd.norm).div cf.snd.norm
      (fun x hx => (pos x hx).ne')).smul cf.snd)
  let H : I × ↥((core F)ᶜ) → X := fun x => if x ∈ U then F (inflate x.1 (f x)) else j x
  have fixed (x) (m : x ∈ U) (le : 1 + x.1.val ≤ ‖(f x).2‖) : H x = j x := by
    simp only [H, ite_eq_left m,inflate,max_eq_right le,
      div_self (pos x m).ne',one_smul,Prod.mk.eta]
    exact back x m
  have outside (x) (hx : x ∈ E) : H x = j x := by
    by_cases m : x ∈ U
    · apply fixed x m
      have le : 2 ≤ ‖(f x).2‖ := le_of_not_gt fun lt => hx ⟨f x,lt,back x m⟩
      linarith [x.1.property.2]
    exact ite_eq_right m
  have ch : Continuous H := by
    apply continuousOn_univ.mp
    rw [← cover]
    exact (cp.congr (g := H) (fun _ hx => ite_eq_left hx)).union_of_isClosed
      (cj.continuousOn.congr outside) cu ce
  have clear (x) (p) (hp : p ∈ Tube) (e : F p = H x) : 1 + x.1.val ≤ ‖p.2‖ := by
    have hp2 : p ∈ DoubleTube := (show ‖p.2‖ ≤ 1 from hp).trans one_lt_two.le
    by_cases m : x ∈ U
    · have h := pos x m
      have norm : ‖(inflate x.1 (f x)).2‖ = max (1+x.1.val) ‖(f x).2‖ := by
        rw [inflate,norm_smul_of_nonneg (by positivity),div_mul_cancel₀ _ h.ne']
      have ok : inflate x.1 (f x) ∈ DoubleTube := norm.le.trans
        (max_le (by linarith [x.1.property.2]) (high _))
      rw [hi hp2 ok (e.trans (ite_eq_left m)),norm]
      exact le_max_left _ _
    exact (m ⟨p,hp2,e.trans (ite_eq_right m)⟩).elim
  have into (x) : H (0,x) ∈ exterior F := by
    rintro ⟨p,hp,e⟩
    exact (show ‖p.2‖ < 1 from hp).not_ge (by simpa using clear (0,x) p (show ‖p.2‖ < 1 from hp).le e)
  let i : exterior F → ↥((core F)ᶜ) := Set.inclusion (exterior_subset F)
  refine ⟨fun x => ⟨H (0,x),into x⟩,(ch.comp (continuous_const.prodMk continuous_id)).subtype_mk _,
    ?_,fun x => H (x.1,i x.2),ch.comp (continuous_fst.prodMk
    (continuous_snd.subtype_val.subtype_mk _)),?_,?_⟩
  · intro x p e hp
    have hp2 : p ∈ DoubleTube := (show ‖p.2‖ ≤ 1 from hp).trans one_lt_two.le
    have eq : f (0,x) = p := by
      change (invFun G x.val).val = p
      rw [e]
      exact congrArg Subtype.val (leftInverse_invFun inj (⟨p,hp2⟩ : DoubleTube))
    have mem : (0,x) ∈ U := ⟨p,hp2,e.symm⟩
    simp [H,mem,eq,inflate,max_eq_left (show ‖p.2‖ ≤ 1 from hp)]
  · intro x
    by_cases m : (0,i x) ∈ U
    · exact fixed _ m (by simpa using (show 1 ≤ ‖(f (0,i x)).2‖ from
        le_of_not_gt fun lt => x.property ⟨_,lt,back _ m⟩))
    exact ite_eq_right m
  rintro t ht x ⟨p,hp,e⟩
  exact (lt_add_of_pos_right 1 ht).not_ge ((clear (t,i x) p hp e).trans hp)

end
end WeakSakuma.Radial

end

section

namespace WeakSakuma
open Set Topology Function
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

variable {X : Type*} [TopologicalSpace X]

namespace Crossing
def lo (t : I) : I :=
  ⟨t.val/2,div_nonneg t.property.1 zero_le_two,(half_le_self t.property.1).trans t.property.2⟩

def hi (t : I) : I :=
  ⟨(1+t.val)/2,div_nonneg (add_nonneg zero_le_one t.property.1) zero_le_two,
    (div_le_iff₀ two_pos).mpr (by rw [one_mul,← one_add_one_eq_two]; exact add_le_add le_rfl t.property.2)⟩

theorem hi_one : hi 1 = 1 := Subtype.ext (add_self_div_two (1:ℝ))

end Crossing
open Crossing

theorem glue_annulus {A D : 𝕋₁ × I → X}
    (ha : IsEmbedding A) (hd : IsSpanningDisk (fun s => A (s,1)) D)
    (out : ∀ s (r : I), r ≠ 0 → D (s,r) ∉ range A) :
    ∃ E, IsSpanningDisk (fun s => A (s,0)) E ∧ range E = range A ∪ range D := by
  let P (s : 𝕋₁) : Path (A (s,0)) (A (s,1)) :=
    ⟨⟨fun r => A (s,r),ha.continuous.comp (continuous_const.prodMk continuous_id)⟩,rfl,rfl⟩
  let Q (s : 𝕋₁) : Path (A (s,1)) (D (s,1)) :=
    ⟨⟨fun r => D (s,r),hd.1.comp (continuous_const.prodMk continuous_id)⟩,hd.2.1 s,rfl⟩
  let E (p : 𝕋₁ × I) := ((P p.1).trans (Q p.1)) p.2
  have ce : Continuous E := Path.trans_continuous_family P ha.continuous Q hd.1
  have part (p : 𝕋₁ × I) :
      (∃ r : I, p.2 = lo r ∧ E p = A (p.1,r)) ∨
      (∃ r : I, p.2 = hi r ∧ r ≠ 0 ∧ E p = D (p.1,r)) := by
    unfold E
    rw [Path.trans_apply]
    split_ifs with h
    · exact Or.inl ⟨_,Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero).symm,rfl⟩
    refine Or.inr ⟨_,Subtype.ext ?_,?_,rfl⟩
    · change p.2.val = (1+(2*p.2.val-1))/2
      rw [add_sub_cancel,mul_div_cancel_left₀ _ two_ne_zero]
    intro eq
    have bad : 2*p.2.val - 1 = 0 := congrArg Subtype.val eq
    exact h ((le_div_iff₀' two_pos).mpr (sub_eq_zero.mp bad).le)
  refine ⟨E,⟨ce,fun s => ((P s).trans (Q s)).source,?_⟩,?_⟩
  · intro p q
    constructor
    · intro eq
      rcases part p with ⟨r,hr,er⟩ | ⟨r,hr,nr,er⟩ <;>
        rcases part q with ⟨t,ht,et⟩ | ⟨t,ht,nt,et⟩ <;> rw [er,et] at eq
      · obtain ⟨a,b⟩ := Prod.mk.inj (ha.injective eq)
        subst t
        exact Or.inl (Prod.ext a (hr.trans ht.symm))
      · exact (out _ _ nt ⟨_,eq⟩).elim
      · exact (out _ _ nr ⟨_,eq.symm⟩).elim
      rcases (hd.2.2 _ _).mp eq with same | ⟨a,b⟩
      · obtain ⟨a,b⟩ := Prod.mk.inj same
        subst t
        exact Or.inl (Prod.ext a (hr.trans ht.symm))
      exact Or.inr ⟨hr.trans ((congrArg hi a).trans hi_one),ht.trans ((congrArg hi b).trans hi_one)⟩
    rintro (rfl | ⟨hp,hq⟩)
    · rfl
    unfold E
    rw [hp,hq,Path.target,Path.target]
    exact (hd.2.2 _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  have decomp (B : 𝕋₁ × I → X) : range B = ⋃ s, range (fun t => B (s,t)) := by
    ext x
    simp [Prod.exists]
  rw [decomp E,decomp A,decomp D,← iUnion_union_distrib]
  exact iUnion_congr fun s => Path.trans_range (P s) (Q s)

variable [T2Space X]

omit [T2Space X] in

theorem trace_matching {u v : 𝕋₁ → X} (hu : IsEmbedding u) (hv : IsEmbedding v)
    (same : range u = range v) : ∃ h : 𝕋₁ ≃ₜ 𝕋₁, ∀ s, v (h s) = u s := by
  let m := hu.toHomeomorph.trans (Homeomorph.setCongr same)
  refine ⟨m.trans hv.toHomeomorph.symm,fun s => ?_⟩
  exact congrArg Subtype.val (hv.toHomeomorph.apply_symm_apply (m s))

theorem boundary_emb : IsEmbedding diskBoundary := by
  have c : Continuous diskBoundary := diskPoint_spans.1.comp
    (continuous_id.prodMk continuous_const)
  refine (c.isClosedEmbedding ?_).isEmbedding
  intro s t e
  rcases (diskPoint_spans.2.2 (s,0) (t,0)).mp e with h | ⟨h,_⟩
  · exact congrArg Prod.fst h
  exact (zero_ne_one (show (0 : I) = 1 from h)).elim

theorem splice_cap {A : 𝕋₁ × I → X} {D : StandardDisk → X}
    (a : IsEmbedding A) (d : IsEmbedding D)
    (same : range (fun s => A (s,1)) = range (D ∘ diskBoundary))
    (out : ∀ z : StandardDisk, ‖z.val‖ < 1 → D z ∉ range A) :
    ∃ E : StandardDisk → X, IsClosedEmbedding E ∧
      (∀ s, E (diskBoundary s) = A (s,0)) ∧ range E = range A ∪ range D := by
  have rim : IsEmbedding (fun s => A (s,1)) := by
    have c : Continuous (fun s => A (s,1)) :=
      a.continuous.comp (continuous_id.prodMk continuous_const)
    refine (c.isClosedEmbedding ?_).isEmbedding
    intro s t e
    exact (Prod.mk.inj (a.injective e)).1
  obtain ⟨h,matchH⟩ := trace_matching rim (d.comp boundary_emb) same
  let a' : 𝕋₁ ≃ₜ ↥(Metric.sphere (0 : ℂ) 1) := h.trans angleMap
  let G := D ∘ radiusPoint a'
  have cap : IsSpanningDisk (fun s => A (s,1)) G :=
    ⟨d.continuous.comp (radius_spans a').1,matchH,fun p q =>
      d.injective.eq_iff.trans ((radius_spans a').2.2 p q)⟩
  have clean (s : 𝕋₁) (r : I) (hr : r ≠ 0) : G (s,r) ∉ range A := by
    apply out
    change ‖(diskPoint (h s,r)).val‖ < 1
    rw [diskPoint_norm]
    exact sub_lt_self _ (r.property.1.lt_of_ne (fun e => hr (Subtype.ext e.symm)))
  obtain ⟨H,hH,im⟩ := glue_annulus a cap clean
  obtain ⟨E,he,bd⟩ := hH.standard_disk
  refine ⟨E,he,fun s => (bd (s,0)).trans (hH.2.1 s),?_⟩
  rw [← diskPoint_surjective.range_comp E,show E ∘ diskPoint = H from funext bd,im]
  unfold G
  rw [(radius_surjective a').range_comp]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [T2Space X] in

theorem double_deck {q : Y → X} (cov : IsCoveringMap q)
    (two : ∀ x, ∃! y, x ≠ y ∧ q x = q y) :
    ∃ τ : Y ≃ₜ Y, Involutive τ ∧ (∀ y, τ y ≠ y) ∧
      ∀ x y, q x = q y ↔ x = y ∨ τ x = y := by
  let t (x : Y) := (two x).exists.choose
  have prop (x : Y) : x ≠ t x ∧ q x = q (t x) := (two x).exists.choose_spec
  have other (x y : Y) (ne : x ≠ y) (eq : q x = q y) : t x = y :=
    (two x).unique (prop x) ⟨ne,eq⟩
  have inv : Involutive t := fun x => other _ _ (prop x).1.symm (prop x).2.symm
  have cont : Continuous t := by
    rw [continuous_def]
    intro U hu
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨W,V,hw,hv,xw,txv,apart⟩ := t2_separation (prop x).1
    refine ⟨W ∩ q ⁻¹' (q '' (V ∩ U)),?_,
      hw.inter ((cov.isOpenMap _ (hv.inter hu)).preimage cov.continuous),
      xw, t x, ⟨txv,hx⟩,(prop x).2.symm⟩
    rintro y ⟨yw,z,⟨zv,zu⟩,ez⟩
    have ne : y ≠ z := fun e => Set.disjoint_left.mp apart yw (e.symm ▸ zv)
    rw [mem_preimage,other y z ne ez.symm]
    exact zu
  let τ : Y ≃ₜ Y := ⟨⟨t,t,inv,inv⟩,cont,cont⟩
  refine ⟨τ,inv,fun x => (prop x).1.symm,?_⟩
  intro x y
  constructor
  · intro e
    exact or_iff_not_imp_left.mpr (fun ne => other x y ne e)
  rintro (rfl | rfl)
  · rfl
  exact (prop x).2

end
end WeakSakuma

end

section

namespace WeakSakuma.Tower
open Set Function Topology unitInterval
noncomputable section

structure Complex (V : Type) [Fintype V] where
  points : Set (V → ℝ)
  nonneg : ∀ x ∈ points, ∀ i, 0 ≤ x i
  total : ∀ x ∈ points, ∑ i, x i = 1
  face : ∀ x ∈ points, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i = 1) →
    (∀ i, x i = 0 → y i = 0) → y ∈ points

namespace Complex

variable {V : Type} [Fintype V] (K : Complex V) (S : Finset V)

def mass (S : Finset V) (x : V → ℝ) : ℝ := ∑ i ∈ S, x i

def core : Set (V → ℝ) := K.points ∩ {x | ∀ i ∉ S, x i = 0}

def vertex [DecidableEq V] (i j : V) : ℝ := if j = i then 1 else 0

omit [Fintype V] in
theorem vertex_nonneg [DecidableEq V] (i j : V) : 0 ≤ vertex i j := by
  unfold vertex
  split <;> norm_num

theorem vertex_mass [DecidableEq V] (i : V) : ∑ j, vertex i j = 1 := by simp [vertex]

theorem vertex_mem [DecidableEq V] {x : V → ℝ} (hx : x ∈ K.points) {i : V} (hi : x i ≠ 0) :
    vertex i ∈ K.points :=
  K.face _ hx _ (vertex_nonneg _) (vertex_mass _)
    (fun j h => ite_eq_right (fun e : j = i => hi (e ▸ h)))

theorem from_all_but_one {K : Complex V} (x y : ↥K.points) (i : V)
    (same : ∀ j, j ≠ i → x.val j = y.val j) : x = y := by
  ext j
  by_cases e : j = i
  · subst j
    apply sub_eq_zero.mp
    rw [← Fintype.sum_eq_single i (f := fun k => x.val k - y.val k)
      (fun k n => sub_eq_zero.mpr (same k n)), Finset.sum_sub_distrib,
      K.total _ x.property,K.total _ y.property,sub_self]
  exact same j e

theorem mix {x y z : V → ℝ} (hz : z ∈ K.points) (hx : x ∈ K.points) (hy : y ∈ K.points)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (sub : ∀ i, z i = 0 → (a • x + b • y) i = 0) : a • x + b • y ∈ K.points := by
  refine K.face z hz _ (fun i => ?_) ?_ sub
  · exact add_nonneg (mul_nonneg ha (K.nonneg _ hx i)) (mul_nonneg hb (K.nonneg _ hy i))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,K.total _ hx,K.total _ hy,mul_one,hab]

theorem near_face {x z : V → ℝ} (hx : x ∈ K.points) (hz : z ∈ K.points)
    (sub : ∀ i, z i = 0 → x i = 0) {U : Set (V → ℝ)} (near : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ K.points ∧ ∀ i, y i = 0 ↔ z i = 0 := by
  have cl : x ∈ closure (openSegment ℝ x z) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨_,hy,a,b,ha,hb,ab,rfl⟩ := (mem_closure_iff_nhds.mp cl) U near
  have off (i) (h : z i = 0) : (a • x + b • z) i = 0 := by simp [h,sub i h]
  refine ⟨_,hy,K.mix hz hx hz ha.le hb.le ab off,fun i => ⟨fun h => ?_,off i⟩⟩
  exact le_antisymm (le_of_not_gt fun p => (add_pos_of_nonneg_of_pos
    (mul_nonneg ha.le (K.nonneg _ hx i)) (mul_pos hb p)).ne' h) (K.nonneg _ hz _)

omit [Fintype V] in
theorem mass_continuous : Continuous (mass S) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem mass_one {x : V → ℝ} (h : x ∈ K.core S) : mass S x = 1 :=
  (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => h.2 i hi)).trans (K.total x h.1)

theorem compact : IsCompact K.points := by
  classical
  let faces := {s : Set V // ∃ x ∈ K.points, ∀ i, i ∈ s ↔ x i ≠ 0}
  let F (s : faces) : Set (V → ℝ) :=
    {x | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩ {x | ∑ i, x i = 1} ∩
      ⋂ i ∈ (s.val)ᶜ, {x | x i = 0}
  have eq : K.points = ⋃ s, F s := by
    ext x
    constructor
    · intro hx
      apply mem_iUnion.mpr
      refine ⟨⟨{i | x i ≠ 0},x,hx,fun _ => Iff.rfl⟩,
        ⟨fun i => ⟨K.nonneg x hx i,?_⟩,K.total x hx⟩,?_⟩
      · exact (Finset.single_le_sum (f := x) (fun j _ => K.nonneg x hx j)
          (Finset.mem_univ i)).trans_eq (K.total x hx)
      · exact mem_iInter₂.mpr fun _ hi => not_not.mp hi
    · intro hx
      obtain ⟨s,⟨bound,total⟩,off⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy,supp⟩ := s.property
      exact K.face y hy x (fun i => (bound i).1) total (fun i hi =>
        mem_iInter₂.mp off i (fun h => (supp i).mp h hi))
  rw [eq]
  apply isCompact_iUnion
  intro s
  have closed : IsClosed {x : V → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (mass_continuous Finset.univ) continuous_const
  exact ((isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right closed).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)

theorem core_compact : IsCompact (K.core S) := by
  have eq : K.core S = K.points ∩ ⋂ i ∉ S, {x | x i = 0} := by
    ext
    simp [core]
  rw [eq]
  exact K.compact.inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

variable [DecidableEq V]

end Complex

end
end WeakSakuma.Tower

end

section

namespace WeakSakuma.Tower
open Set Function Topology
noncomputable section

variable {D : Type*} [TopologicalSpace D] {A B : Stage D}

structure Projection (A B : Stage D) where
  q : B.X → A.X
  cont : Continuous q
  proj : ∀ x, q (B.f x) = A.f x

namespace Projection

variable (r : Projection A B)

include r in
theorem down {x y : D} (h : B.f x = B.f y) : A.f x = A.f y :=
  (r.proj x).symm.trans ((congrArg r.q h).trans (r.proj y))

end Projection

end
end WeakSakuma.Tower

end

section

namespace WeakSakuma

section Deck
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PreconnectedSpace E]
  {p : E → X} {d : E → E}

end Deck
end WeakSakuma

end

section

namespace WeakSakuma.Radial
open Set Function
noncomputable section

variable {X : Type*} (f : ↥DoubleTube → X)

end
end WeakSakuma.Radial

end

section

namespace WeakSakuma
open Set Topology Radial
noncomputable section

def rim (s : T) : ℝ × ℝ := (square s).val

theorem rim_cont : Continuous rim := square.continuous.subtype_val

@[simp] theorem rim_norm (s : T) : ‖rim s‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right,rim] using (square s).property

theorem rim_inj : Function.Injective rim := fun _ _ h => square.injective (Subtype.ext h)

def angle (v : ℝ × ℝ) (hv : 0 < ‖v‖) : T :=
  square.symm ⟨‖v‖⁻¹ • v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr hv.le),
      inv_mul_cancel₀ hv.ne']⟩

@[simp] theorem rim_angle (v : ℝ × ℝ) (hv : 0 < ‖v‖) :
    rim (angle v hv) = ‖v‖⁻¹ • v := by simp [rim,angle]

theorem angle_cont {v : I → ℝ × ℝ} (cv : Continuous v) (hv : ∀ t, 0 < ‖v t‖) :
    Continuous (fun t => angle (v t) (hv t)) :=
  square.symm.continuous.comp (((cv.norm.inv₀ (fun t => (hv t).ne')).smul cv).subtype_mk _)

variable {X : Type*} [TopologicalSpace X] {F : Domain → X}

def ExteriorWinding (F : Domain → X) (n : ℤ) : Prop :=
  ∃ (u : I → Domain) (a : I → ℝ), Continuous u ∧ u 1 = u 0 ∧
    (∀ t, 0 < ‖(u t).2‖ ∧ ‖(u t).2‖ ≤ 1) ∧
    Continuous a ∧ (∀ t, modOne (a t) = (u t).1) ∧ a 1 = a 0 + n ∧
    ∃ v : I → ↥((core F)ᶜ), (∀ t, (v t).val = F (u t)) ∧ Fills v

def TotalOne (F : Domain → X) : Prop :=
  ∃ ns : List ℤ, (∀ n ∈ ns, ExteriorWinding F n) ∧ ns.sum = 1

def boundaryMap (hi : InjOn F Tube) (p : Tor) : exterior F :=
  ⟨F (p.1,rim p.2),mem_exterior hi (p := (p.1,rim p.2)) (rim_norm _)⟩

theorem boundary_cont (cf : Continuous F) (hi : InjOn F Tube) :
    Continuous (boundaryMap hi) :=
  (cf.comp (continuous_fst.prodMk (rim_cont.comp continuous_snd))).subtype_mk _

theorem fill_boundary (cf : Continuous F) (hi : InjOn F Tube)
    (r : ↥((core F)ᶜ) → exterior F) (cr : Continuous r)
    (proj : ∀ x p, x.val = F p → p ∈ Tube → (r x).val = F (p.1,‖p.2‖⁻¹ • p.2))
    {n : ℤ} (h : ExteriorWinding F n) :
    ∃ m : ℤ, Fills (boundaryMap hi ∘ torusLoop n m) := by
  obtain ⟨u,a,cu,eu,hu,ca,ha,na,v,hv,fill⟩ := h
  let y (t : I) := angle (u t).2 (hu t).1
  have cy : Continuous y := angle_cont cu.snd (fun t => (hu t).1)
  have ey : y 1 = y 0 := by
    have same : ∀ (x z : Domain) (px : 0 < ‖x.2‖) (pz : 0 < ‖z.2‖),
        x = z → angle x.2 px = angle z.2 pz := by
      rintro x z px pz rfl
      rfl
    exact same _ _ _ _ eu
  obtain ⟨b,m,cb,hb,mb⟩ := circle_lift y cy ey
  refine ⟨m,fill_standard (boundary_cont cf hi) ca cb na mb ?_⟩
  have eq : boundaryMap hi ∘ liftPair a b = r ∘ v := by
    funext t
    apply Subtype.ext
    change F (modOne (a t),rim (modOne (b t))) = (r (v t)).val
    rw [proj (v t) (u t) (hv t) (hu t).2,ha]
    have yy : modOne (b t) = y t := hb t
    rw [yy]
    exact congrArg (fun w => F ((u t).1,w)) (rim_angle _ _)
  rw [eq]
  exact fill.map cr

def slope (F : Domain → X) (m : ℤ) (s : T) := F (s,rim (m • s))

theorem slope_embedding [T2Space X] (cf : Continuous F) (hi : InjOn F Tube) (m : ℤ) :
    IsClosedEmbedding (slope F m) := by
  have cont : Continuous (slope F m) :=
    cf.comp (continuous_id.prodMk (rim_cont.comp (continuous_zsmul m)))
  apply cont.isClosedEmbedding
  intro s t h
  exact congrArg Prod.fst (hi (x₁ := (s,rim (m • s))) (x₂ := (t,rim (m • t)))
    (by simp [Tube]) (by simp [Tube]) h)

end
end WeakSakuma

end

section

namespace WeakSakuma
open Topology Set Radial
noncomputable section
variable {X : Type*} [TopologicalSpace X] {F : Domain → X}

structure ProperMap (F : Domain → X) (m : ℤ) (f : StandardDisk → X) : Prop where
  cont : Continuous f
  boundary : ∀ s, f (diskBoundary s) = slope F m s
  proper : ∀ z, ‖z.val‖ < 1 → f z ∉ F '' Tube

theorem disk_of_total [T2Space X] (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne F) :
    ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧ ∃ f : StandardDisk → X, ProperMap F m f := by
  obtain ⟨r,cr,proj,H,ch,zero,out⟩ := radial_motion F cf hi ho
  obtain ⟨ns,h,one⟩ := total
  have hu := unit_inj F hi
  obtain ⟨m,fill⟩ := fill_list (boundary_cont cf hu) ns
    (fun n hn => fill_boundary cf hu r cr proj (h n hn))
  rw [one] at fill
  have h : Fills (fun t : I => (boundaryMap hu ∘ twist m) (modOne t.val)) := by
    simpa only [Function.comp_def,torusLoop_unit] using fill
  obtain ⟨G,bd⟩ := (fills_disk (E := ℂ) angleMap).mp h
  let ψ (z : StandardDisk) : I :=
    ⟨1 - ‖z.val‖,sub_nonneg.mpr (mem_closedBall_zero_iff.mp z.property),
      sub_le_self _ (norm_nonneg _)⟩
  have cψ : Continuous ψ := (continuous_const.sub continuous_subtype_val.norm).subtype_mk _
  refine ⟨m,slope_embedding cf hu m,fun z => H (ψ z,G z),
    ch.comp (cψ.prodMk G.continuous),?_,fun z hz => out (ψ z) (sub_pos.mpr hz) _⟩
  intro s
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico s
  have e : ψ (diskBoundary t) = 0 := Subtype.ext (by simp [ψ,diskBoundary])
  rw [e,zero]
  exact congrArg Subtype.val (bd ⟨t,ht.1,ht.2.le⟩)

end
end WeakSakuma

end

section
namespace WeakSakuma
open Set Topology
noncomputable section

theorem disk_contractible : ContractibleSpace StandardDisk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩

end
end WeakSakuma

end

end
