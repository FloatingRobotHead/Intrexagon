module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.MainTheorem
public import Intrexagon.TrefoilGeometry
public import Mathlib.Data.Nat.Find

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.RationalBounds -/
section

/-! # Rational balls for evaluating a polynomial with certified error
The filter is allowed to be bottom. This lets one proof handle both one
fixed set of measurements and a sequence of increasingly precise ones. -/
namespace Tame.Minor.Search
open Filter Topology Set

structure Bound where
  mid : ℚ
  err : ℚ
deriving Repr

namespace Bound

instance : Add Bound := ⟨fun a b => ⟨a.mid+b.mid, a.err+b.err⟩⟩
instance : Sub Bound := ⟨fun a b => ⟨a.mid-b.mid, a.err+b.err⟩⟩
instance : Neg Bound := ⟨fun a => ⟨-a.mid, a.err⟩⟩
instance : Mul Bound := ⟨fun a b => ⟨a.mid*b.mid,
  |a.mid| * b.err + |b.mid| * a.err + a.err*b.err⟩⟩

def positive (a : Bound) : Bool := decide (a.err < a.mid)
def Fits (a : Bound) (x : ℝ) : Prop := |(a.mid : ℝ) - x| ≤ (a.err : ℝ)

variable {x y : ℝ} {u v : Bound}

theorem Fits.valid (h : u.Fits x) (p : u.positive = true) : 0 < x := by
  have g : (u.err : ℝ) < u.mid := Rat.cast_lt.mpr (of_decide_eq_true p)
  have y := (le_abs_self _).trans_lt (lt_of_le_of_lt h g)
  linarith

theorem Fits.add (h : u.Fits x) (k : v.Fits y) : (u+v).Fits (x+y) := by
  change |((u.mid+v.mid : ℚ) : ℝ) - (x+y)| ≤ ((u.err+v.err : ℚ) : ℝ)
  rw [Rat.cast_add,Rat.cast_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Fits.sub (h : u.Fits x) (k : v.Fits y) : (u-v).Fits (x-y) := by
  change |((u.mid-v.mid : ℚ) : ℝ) - (x-y)| ≤ ((u.err+v.err : ℚ) : ℝ)
  rw [Rat.cast_sub,Rat.cast_add,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h k)

theorem Fits.neg (h : u.Fits x) : (-u).Fits (-x) := by
  change |((-u.mid : ℚ) : ℝ) - -x| ≤ (u.err : ℝ)
  rwa [Rat.cast_neg,neg_sub_neg,abs_sub_comm]

theorem Fits.mul (h : u.Fits x) (k : v.Fits y) : (u*v).Fits (x*y) := by
  change |((u.mid*v.mid : ℚ) : ℝ) - x*y| ≤
    ((|u.mid| * v.err + |v.mid| * u.err + u.err*v.err : ℚ) : ℝ)
  push_cast
  have e : (u.mid : ℝ)*v.mid-x*y =
      u.mid*((v.mid : ℝ)-y)+v.mid*((u.mid : ℝ)-x)-((u.mid : ℝ)-x)*((v.mid : ℝ)-y) := by ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

end Bound

structure Tracks (F : Filter ℕ) (f : ℕ → Bound) (x : ℝ) : Prop where
  fits : ∀ n, (f n).Fits x
  tight : Tendsto (fun n => ((f n).err : ℝ)) F (𝓝 0)

namespace Tracks
variable {x y : ℝ} {u : Bound} {f g : ℕ → Bound} {F : Filter ℕ}

theorem fixed (h : u.Fits x) : Tracks ⊥ (fun _ => u) x := ⟨fun _ => h, tendsto_bot⟩

theorem mid (a : Tracks F f x) : Tendsto (fun n => ((f n).mid : ℝ)) F (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact a.fits n) a.tight

theorem positive (a : Tracks F f x) (p : 0 < x) :
    ∀ᶠ n in F, (f n).positive = true :=
  (a.tight.eventually_lt a.mid p).mono fun _ h => decide_eq_true (Rat.cast_lt.mp h)

theorem add (a : Tracks F f x) (b : Tracks F g y) :
    Tracks F (fun n => f n+g n) (x+y) := by
  refine ⟨fun n => (a.fits n).add (b.fits n),?_⟩
  change Tendsto (fun n => (((f n).err+(g n).err : ℚ) : ℝ)) F (𝓝 0)
  simp only [Rat.cast_add]
  simpa only [add_zero] using a.tight.add b.tight

theorem sub (a : Tracks F f x) (b : Tracks F g y) :
    Tracks F (fun n => f n-g n) (x-y) :=
  ⟨fun n => (a.fits n).sub (b.fits n),(a.add b).tight⟩

theorem neg (a : Tracks F f x) : Tracks F (fun n => -f n) (-x) :=
  ⟨fun n => (a.fits n).neg,a.tight⟩

theorem mul (a : Tracks F f x) (b : Tracks F g y) :
    Tracks F (fun n => f n*g n) (x*y) := by
  refine ⟨fun n => (a.fits n).mul (b.fits n),?_⟩
  change Tendsto (fun n => ((|(f n).mid| * (g n).err + |(g n).mid| * (f n).err +
    (f n).err*(g n).err : ℚ) : ℝ)) F (𝓝 0)
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
  simpa only [mul_zero,add_zero] using
    ((a.mid.abs.mul b.tight).add (b.mid.abs.mul a.tight)).add (a.tight.mul b.tight)

end Tracks
end Tame.Minor.Search
end

/-! ## Intrexagon.RationalMinor -/
section

/-! # Computation of a signed affine minor by a scalar triple product -/
namespace Tame.Minor.Search
open Filter Topology Set
variable {F : Filter ℕ}
open Matrix

abbrev Block (R : Type) := Fin 6 → Fin 3 → R
abbrev Data := Block Bound

def diff {R : Type} [Sub R] (a : Block R) (i j : Fin 6) (k : Fin 3) :=
  a j k - a i k

def volume {R : Type} [Sub R] [Mul R] [Add R] (a : Block R)
    (i j k l : Fin 6) :=
  let b := diff a i j
  let c := diff a i k
  let d := diff a i l
  b 0 * (c 1*d 2-c 2*d 1) - b 1 * (c 0*d 2-c 2*d 0) + b 2 * (c 0*d 1-c 1*d 0)

theorem signed_volume (P : Fin 6 → Space) (i j k l : Fin 6) :
    volume (fun i r => P i r) i j k l = m (ordinary P) i j k l := by
  -- Subtract the first row from each other row. The first column now
  -- has just one nonzero entry, and the remaining rows are the differences.
  let B := frame (ordinary P) i j k l
  let A : Square := Matrix.of ![B 0,B 1 - B 0,B 2 - B 0,B 3 - B 0]
  have move : det A = m (ordinary P) i j k l := by
    apply det_eq_of_forall_row_eq_smul_add_const ![0,-1,-1,-1] 0 rfl
    have step (X : Row) : ∀ t, (X - B 0) t = X t + (-1) * B 0 t :=
      fun t => by rw [Pi.sub_apply,neg_one_mul,sub_eq_add_neg]
    intro r t
    revert r
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨by change B 0 t = B 0 t + 0 * B 0 t; rw [zero_mul,add_zero],
      step (B 1) t,step (B 2) t,step (B 3) t⟩
  rw [← move,det_succ_column_zero,Fin.sum_univ_four]
  simp only [show A 0 0 = 1 from rfl,show A 1 0 = 0 from sub_self (1:ℝ),
    show A 2 0 = 0 from sub_self (1:ℝ),show A 3 0 = 0 from sub_self (1:ℝ),
    mul_zero,zero_mul,add_zero,Fin.val_zero,pow_zero,one_mul]
  rw [det_succ_row_zero,Fin.sum_univ_three]
  simp only [det_fin_two,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
    pow_zero,pow_one,neg_one_sq,one_mul,neg_mul,← sub_eq_add_neg]
  rfl

def Reads (F : Filter ℕ) (A : ℕ → Data) (P : Fin 6 → Space) : Prop :=
  ∀ i c, Tracks F (fun n => A n i c) (P i c)

variable {A : ℕ → Data} {P : Fin 6 → Space}

theorem Reads.volume_ok (h : Reads F A P) (i j k l : Fin 6) :
    Tracks F (fun n => volume (A n) i j k l) (m (ordinary P) i j k l) := by
  rw [← signed_volume]
  let t (j : Fin 6) (c : Fin 3) := (h j c).sub (h i c)
  exact (((t j 0).mul (((t k 1).mul (t l 2)).sub ((t k 2).mul (t l 1)))).sub
    ((t j 1).mul (((t k 0).mul (t l 2)).sub ((t k 2).mul (t l 0))))).add
    ((t j 2).mul (((t k 0).mul (t l 1)).sub ((t k 1).mul (t l 0))))

end Tame.Minor.Search
end

/-! ## Intrexagon.RationalSigns -/
section

/-! # The Boolean test and its soundness and eventual success -/
namespace Tame.Minor.Search
open Filter Topology Set
variable {f : ℕ → Bound} {F : Filter ℕ}
variable {A : ℕ → Data} {P : Fin 6 → Space}

def test (A : Data) : Bool :=
  let b := volume A 1 3 4 5
  (b * (-volume A 0 3 4 5)).positive &&
  (b * (volume A 0 1 3 5)).positive &&
  (b * (-volume A 0 1 4 5)).positive &&
  (b * (volume A 0 1 3 4)).positive &&
  (b * (-volume A 2 3 4 5)).positive &&
  (b * (-volume A 1 2 3 5)).positive &&
  (b * (volume A 1 2 4 5)).positive &&
  (b * (volume A 1 2 3 4)).positive &&
  (b * (-volume A 0 2 3 5)).positive &&
  (b * (-volume A 0 1 2 5)).positive

/-- Try every cyclic start in both directions, always retaining the
original increasing order of the parameters in the output. -/
def accept (A : Data) : Bool :=
  (List.finRange 6).any fun k => test (fun i => A (i+k)) || test (fun i => A (-i+k))

theorem Reads.signs (h : Reads F A P) (n : ℕ) (p : test (A n) = true) :
    Test (ordinary P) := by
  let b := h.volume_ok 1 3 4 5
  simp only [test,Bool.and_eq_true] at p
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ge,gf⟩,gh⟩,gL⟩,gs⟩,gt⟩,gq⟩,gr⟩,gst⟩,gtq⟩ := p
  have e : 0 < base (ordinary P) * (-m (ordinary P) 0 3 4 5) :=
    ((b.mul ((h.volume_ok 0 3 4 5).neg)).fits n).valid ge
  exact ⟨left_ne_zero_of_mul e.ne',e,
    ((b.mul ((h.volume_ok 0 1 3 5))).fits n).valid gf,
    ((b.mul ((h.volume_ok 0 1 4 5).neg)).fits n).valid gh,
    ((b.mul ((h.volume_ok 0 1 3 4))).fits n).valid gL,
    ((b.mul ((h.volume_ok 2 3 4 5).neg)).fits n).valid gs,
    ((b.mul ((h.volume_ok 1 2 3 5).neg)).fits n).valid gt,
    ((b.mul ((h.volume_ok 1 2 4 5))).fits n).valid gq,
    ((b.mul ((h.volume_ok 1 2 3 4))).fits n).valid gr,
    ((b.mul ((h.volume_ok 0 2 3 5).neg)).fits n).valid gst,
    ((b.mul ((h.volume_ok 0 1 2 5).neg)).fits n).valid gtq⟩

theorem Reads.success (h : Reads F A P) (p : Test (ordinary P)) :
    ∀ᶠ n in F, test (A n) = true := by
  let b := h.volume_ok 1 3 4 5
  filter_upwards [
    (b.mul ((h.volume_ok 0 3 4 5).neg)).positive p.e,
    (b.mul ((h.volume_ok 0 1 3 5))).positive p.f,
    (b.mul ((h.volume_ok 0 1 4 5).neg)).positive p.h,
    (b.mul ((h.volume_ok 0 1 3 4))).positive p.L,
    (b.mul ((h.volume_ok 2 3 4 5).neg)).positive p.s,
    (b.mul ((h.volume_ok 1 2 3 5).neg)).positive p.t,
    (b.mul ((h.volume_ok 1 2 4 5))).positive p.q,
    (b.mul ((h.volume_ok 1 2 3 4))).positive p.r,
    (b.mul ((h.volume_ok 0 2 3 5).neg)).positive p.st,
    (b.mul ((h.volume_ok 0 1 2 5).neg)).positive p.tq]
    with n ge gf gh gL gs gt gq gr gst gtq
  simp only [test,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ge,gf⟩,gh⟩,gL⟩,gs⟩,gt⟩,gq⟩,gr⟩,gst⟩,gtq⟩

theorem Reads.relabel (h : Reads F A P) (σ : Fin 6 → Fin 6) :
    Reads F (fun n i => A n (σ i)) (P ∘ σ) := fun i => h (σ i)

theorem Reads.sound (h : Reads F A P) (n : ℕ) (p : accept (A n) = true) : Certified P := by
  obtain ⟨k,_,ok⟩ := List.any_eq_true.mp p
  apply (certified_iff_cyclic P).mpr
  exact ⟨k,(Bool.or_eq_true_iff.mp ok).imp ((h.relabel (fun i => i+k)).signs n)
    ((h.relabel (fun i => -i+k)).signs n)⟩

theorem Reads.complete (h : Reads F A P) (p : Certified P) :
    ∀ᶠ n in F, accept (A n) = true := by
  have a (k) (m : Test (ordinary (shift P k))) :
      ∀ᶠ n in F, accept (A n) = true := by
    filter_upwards [(h.relabel (fun i => i+k)).success m] with n s
    exact List.any_eq_true.mpr ⟨k,List.mem_finRange _,Bool.or_eq_true_iff.mpr (Or.inl s)⟩
  rcases p with l|r
  · have e : shift P 0 = P := by funext i; simp [shift]
    exact a 0 (by rw [e]; exact l)
  exact a 1 r

end Tame.Minor.Search
end

/-! ## Intrexagon.RationalScan -/
section

/-! # Enumerate strictly increasing tuples without allocating a list of tuples -/
namespace Tame.Minor.Search
open Filter Topology Set
variable {x : ℝ} {u : Bound} {f g : ℕ → Bound}
variable {N k b : ℕ} {α : Type} {j : Fin k → Fin N}

def scan {N : ℕ} {α : Type} : (k : ℕ) → ℕ → ((Fin k → Fin N) → Option α) → Option α
  | 0, _, f => f Fin.elim0
  | k+1, b, f => (List.finRange N).findSome? fun a =>
      if b ≤ a.val then scan k (a.val+1) (fun j => f (Fin.cons a j)) else none

theorem scanned {f : (Fin k → Fin N) → Option α} {x : α} (e : scan k b f = some x) :
    ∃ j, StrictMono j ∧ (∀ i, b ≤ (j i : Fin N).val) ∧ f j = some x := by
  induction k generalizing b with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i, e⟩
  | succ k ih =>
    rw [scan] at e
    obtain ⟨_,a,_,_,ha,_⟩ := List.findSome?_eq_some_iff.mp e
    split_ifs at ha with p
    · obtain ⟨j,s,m,e⟩ := ih ha
      refine ⟨Fin.cons a j, Fin.strictMono_cons.mpr ⟨fun i => Fin.lt_def.mpr (m i),s⟩,?_,e⟩
      intro i
      cases i using Fin.cases with
      | zero => simpa using p
      | succ i => simpa using p.trans (Nat.le_of_lt (m i))
  
theorem scan_covers {f : (Fin k → Fin N) → Option α}
    (e : scan k b f = none) (s : StrictMono j) (m : ∀ i, b ≤ (j i).val) : f j = none := by
  induction k generalizing b with
  | zero =>
    have g : j = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst j
    exact e
  | succ k ih =>
    rw [scan] at e
    have a := List.findSome?_eq_none_iff.mp e (j 0) (List.mem_finRange _)
    rw [ite_eq_left (m 0)] at a
    have u : StrictMono (Fin.tail j) := fun i l g => s (Fin.succ_lt_succ_iff.mpr g)
    have d := ih a u (fun i => Nat.succ_le_of_lt (Fin.lt_def.mp (s (Fin.succ_pos i))))
    rwa [Fin.cons_self_tail] at d

abbrev Slots (k : ℕ) := Fin (2^k)
abbrev Sample (k : ℕ) := Fin 6 → Slots k
abbrev Oracle := (k : ℕ) → Slots k → Fin 3 → Bound

def stage (O : Oracle) (k : ℕ) : Option (Sample k) :=
  scan 6 0 fun j => if accept (O k ∘ j) then some j else none

theorem stage_hit {O : Oracle} {j : Sample k} (p : stage O k = some j) :
    StrictMono j ∧ accept (O k ∘ j) = true := by
  obtain ⟨u,s,_,e⟩ := scanned p
  split_ifs at e with h
  · cases Option.some.inj e
    exact ⟨s,h⟩

theorem stage_covers {O : Oracle} {j : Sample k} (s : StrictMono j)
    (h : accept (O k ∘ j) = true) : ∃ u, stage O k = some u := by
  cases e : stage O k with
  | some u => exact ⟨u,rfl⟩
  | none =>
    have c := scan_covers e s (fun _ => Nat.zero_le _)
    simp [h] at c

end Tame.Minor.Search
end

/-! ## Intrexagon.RationalOracle -/
section

/-! # A sample oracle with shrinking absolute errors
Stage k asks for balls at the grid with denominator 2^k. Its required
radius is at most 1/(k+1). There is no arclength or speed assumption. -/
namespace Tame.Minor.Search
open Filter Topology Set
variable {v : Bound} {g : ℕ → Bound}
variable {K : Knot} {O : Oracle} {k : ℕ}

noncomputable def time (j : Slots k) : ℝ := j.val / ((2^k : ℕ) : ℝ)

def Valid (K : Knot) (O : Oracle) : Prop :=
  ∀ k j c, (O k j c).Fits (K.curve (time j) c) ∧ ((O k j c).err : ℝ) ≤ 1 / ((k:ℝ)+1)

theorem time_mono (k : ℕ) : StrictMono (@time k) := by
  intro i j ij
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < ((2^k : ℕ) : ℝ))).mpr
  exact_mod_cast Fin.lt_def.mp ij

theorem time_range (j : Slots k) : time j ∈ Ico 0 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
   (div_lt_one (by positivity : 0 < ((2^k : ℕ) : ℝ))).mpr (by exact_mod_cast j.isLt)⟩

def refiner (n : ℕ) (j : Slots k) : Slots (n+k) :=
  ⟨2^n*j.val,by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left j.isLt (by positivity)⟩

theorem refiner_mono (n k : ℕ) : StrictMono (@refiner k n) :=
  fun _ _ p => Fin.lt_def.mpr (Nat.mul_lt_mul_of_pos_left (Fin.lt_def.mp p) (by positivity))

theorem time_refiner (n : ℕ) (j : Slots k) : time (refiner n j) = time j := by
  unfold time refiner
  dsimp only
  rw [pow_add, Nat.cast_mul,Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

def atGrid (O : Oracle) (j : Sample k) (n : ℕ) : Data :=
  fun i => O (n+k) (refiner n (j i))

theorem Valid.reads (h : Valid K O) (j : Sample k) :
    Reads atTop (atGrid O j) (K.curve ∘ time ∘ j) := by
  intro i c
  have hits (n : ℕ) : (atGrid O j n i c).Fits (K.curve (time (j i)) c) := by
    simpa only [atGrid,time_refiner] using (h (n+k) (refiner n (j i)) c).1
  refine ⟨hits,squeeze_zero (fun n => (abs_nonneg _).trans (hits n)) (fun n =>
    (h (n+k) (refiner n (j i)) c).2) ?_⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat k)

theorem Valid.inscribed (h : Valid K O) {j : Sample k} (e : stage O k = some j) :
    StrictMono (time ∘ j) ∧ (∀ i, time (j i) ∈ Ico 0 1) ∧
    Certified (K.curve ∘ time ∘ j) ∧ TrefoilHexagon (K.curve ∘ time ∘ j) := by
  obtain ⟨s,p⟩ := stage_hit e
  have r : Reads ⊥ (fun _ => O k ∘ j) (K.curve ∘ time ∘ j) :=
    fun i c => Tracks.fixed (h _ (j i) c).1
  have ok := r.sound 0 p
  exact ⟨(time_mono k).comp s, fun i => time_range (j i),ok,ok.trefoil⟩

theorem Valid.eventual (h : Valid K O) (w : HasCertificate K) :
    ∀ᶠ k in atTop, ∃ j, stage O k = some j := by
  obtain ⟨k,j,s,p⟩ := w.dyadic.exists
  obtain ⟨m,g⟩ := eventually_atTop.mp ((h.reads j).complete p)
  apply eventually_atTop.mpr
  refine ⟨m+k,fun l ml => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, l = n+k := ⟨l-k,by omega⟩
  exact stage_covers ((refiner_mono n k).comp s) (g n (by omega))

/-- Soundness and eventual success of a fully rational, finite stage. -/
theorem rational_test (h : Valid K O) :
    (∀ k j, stage O k = some j → StrictMono (time ∘ j) ∧ (∀ i, time (j i) ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ time ∘ j)) ∧
    (HasCertificate K → ∀ᶠ k in atTop, ∃ j, stage O k = some j) := by
  refine ⟨fun _ _ e => ?_,h.eventual⟩
  obtain ⟨s,t,_,v⟩ := h.inscribed e
  exact ⟨s,t,v⟩

end Tame.Minor.Search
end

/-! ## Intrexagon.RationalRun -/
section

/-! # Searching successive levels until the first success
The bound used for termination occurs only in the proof. The recursive
function inspects each level once, starting at denominator eight. -/
namespace Tame.Minor.Search
open Filter Topology Set
variable {N k b : ℕ} {j : Fin k → Fin N} {K : Knot} {O : Oracle}

/-- The result contains a denominator exponent and six indices.
All proof fields are erased by Lean's compiler. -/
structure Hit (O : Oracle) where
  level : ℕ
  index : Sample level
  large : 3 ≤ level
  found : stage O level = some index
  first : ∀ m : ℕ, 3 ≤ m → m < level → stage O m = none

def Reaches (O : Oracle) : Prop := ∃ k : ℕ, 3 ≤ k ∧ (stage O k).isSome = true

theorem Valid.reaches (h : Valid K O) (w : HasCertificate K) : Reaches O := by
  obtain ⟨k,l,v⟩ := ((eventually_ge_atTop 3).and (h.eventual w)).exists
  exact ⟨k,l,Option.isSome_iff_exists.mpr v⟩

/-- Materialize the three coordinate enclosures of each point just once
per level. The remaining computation reads the two finite arrays. -/
def trial (O : Oracle) (k : ℕ) : Option (Sample k) :=
  let table := Vector.ofFn fun i => Vector.ofFn (O k i)
  scan 6 0 fun j => if accept (fun i c => table[(j i).val][c.val]) then some j else none

theorem trial_eq (O : Oracle) (k : ℕ) : trial O k = stage O k := by
  simp only [trial,stage,Vector.getElem_ofFn,Function.comp_def]

def seek (O : Oracle) (r : Reaches O) (k : ℕ) (l : 3 ≤ k)
    (past : ∀ m : ℕ, 3 ≤ m → m < k → stage O m = none) : Hit O :=
  match h : trial O k with
  | some j => ⟨k,j,l,(trial_eq O k).symm.trans h,past⟩
  | none => seek O r (k+1) (Nat.le_succ_of_le l) (by
      intro m b e
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with g|g
      · exact g.symm ▸ ((trial_eq O k).symm.trans h)
      exact past m b g)
termination_by Nat.find r - k
decreasing_by
  have u := Nat.find_spec r
  have t : k < Nat.find r := by
    by_contra! b
    have a : stage O (Nat.find r) = none := by
      rcases b.eq_or_lt with f|f
      · rwa [f,← trial_eq]
      exact past _ u.1 f
    exact Option.isSome_iff_ne_none.mp u.2 a
  omega

def search (O : Oracle) (r : Reaches O) : Hit O :=
  seek O r 3 le_rfl (fun _ a b => (b.not_ge a).elim)

/-- Exact rational parameters in the original traversal order. -/
def Hit.parameters (a : Hit O) (i : Fin 6) : ℚ :=
  (a.index i).val / ((2 ^ a.level : ℕ) : ℚ)

theorem Hit.cast (a : Hit O) (i : Fin 6) :
    (a.parameters i : ℝ) = time (a.index i) := by simp [parameters,time]

end Tame.Minor.Search
end

/-! ## Intrexagon.RationalFirst -/
section

/-! # The lexicographically first decidable success at a fixed grid -/
namespace Tame.Minor.Search
open Filter Topology Set
variable {N k b : ℕ} {α : Type} {j : Fin k → Fin N} {O : Oracle}

def Before (i j : Fin k → Fin N) :=
  ∃ r, (∀ s < r, i s = j s) ∧ i r < j r

theorem in_prefix {l r : List (Fin N)} {a x : Fin N}
    (e : List.finRange N = l ++ a :: r) (lt : x < a) : x ∈ l := by
  have u := List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange N)
  have m := List.mem_finRange x
  rw [e,List.mem_append,List.mem_cons] at m
  rw [e] at u
  rcases m with i|i|i
  · exact i
  · exact (lt.ne i).elim
  exact (lt.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp u).2.1).1 _ i)).elim

theorem tail_bound {u : Fin (k+1) → Fin N} (s : StrictMono u) :
    ∀ i, (u 0).val+1 ≤ (Fin.tail u i).val :=
  fun i => Nat.succ_le_of_lt (Fin.lt_def.mp (s (Fin.succ_pos i)))

theorem scan_first {f : (Fin k → Fin N) → Option α} {x : α} (e : scan k b f = some x) :
    ∃ j, StrictMono j ∧ (∀ i, b ≤ (j i).val) ∧ f j = some x ∧
      ∀ u, StrictMono u → (∀ i, b ≤ (u i).val) → Before u j → f u = none := by
  induction k generalizing b with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,e,
      fun _ _ _ h => Fin.elim0 h.choose⟩
  | succ k ih =>
    rw [scan] at e
    obtain ⟨l,a,r,split,ha,earlier⟩ := List.findSome?_eq_some_iff.mp e
    split_ifs at ha with good
    obtain ⟨j,s,m,hit,first⟩ := ih ha
    refine ⟨Fin.cons a j,Fin.strictMono_cons.mpr ⟨fun i => Fin.lt_def.mpr (m i),s⟩,?_,hit,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact good
      | succ i => simpa using good.trans (Nat.le_of_lt (m i))
    rintro u su bu ⟨i,h,t⟩
    have st : StrictMono (Fin.tail u) := fun i l g => su (Fin.succ_lt_succ_iff.mpr g)
    cases i using Fin.cases with
    | zero =>
      have z := earlier (u 0) (in_prefix split t)
      rw [ite_eq_left (bu 0)] at z
      have v := scan_covers z st (tail_bound su)
      rwa [Fin.cons_self_tail] at v
    | succ i =>
      have e : u 0 = a := h 0 (Fin.succ_pos _)
      have k : Before (Fin.tail u) j :=
        ⟨i,fun y m => h (Fin.succ y) (Fin.succ_lt_succ_iff.mpr m),t⟩
      have z := first (Fin.tail u) st (by rw [← e]; exact tail_bound su) k
      rwa [← e,Fin.cons_self_tail] at z

theorem stage_first {j : Sample k} (e : stage O k = some j) {u : Sample k}
    (s : StrictMono u) (b : Before u j) : accept (O k ∘ u) = false := by
  obtain ⟨v,_,_,a,m⟩ := scan_first e
  split_ifs at a with p
  have d := m u s (fun _ => Nat.zero_le _) (by rwa [Option.some.inj a])
  simpa using d

end Tame.Minor.Search
end

/-! ## Intrexagon.RationalCorrect -/
section

/-! # The returned parameters and minimality of the winning sample -/
namespace Tame.Minor.Search
open Filter Topology Set
variable {N k : ℕ} {j : Fin k → Fin N} {K : Knot} {O : Oracle}

/-- The search stops at the first successful level. Within that level it
returns the first accepted increasing tuple in lexicographic order. -/
theorem Hit.minimal (a : Hit O) :
    (∀ m, 3 ≤ m → m < a.level → stage O m = none) ∧
    StrictMono a.index ∧ accept (O a.level ∘ a.index) = true ∧
    ∀ u, StrictMono u → Before u a.index → accept (O a.level ∘ u) = false := by
  obtain ⟨s,p⟩ := stage_hit a.found
  exact ⟨a.first,s,p,fun _ => stage_first a.found⟩

/-- Correctness on the original parametrized curve, including simplicity
and the explicit ambient isotopy. No nontriviality assumption is needed
to interpret a successful test. -/
theorem Hit.correct (a : Hit O) (h : Valid K O) :
    let t := fun i => (a.parameters i : ℝ)
    StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
    Certified (K.curve ∘ t) ∧ Function.Injective (K.curve ∘ t) ∧
    Function.Injective (polygonMap (K.curve ∘ t)) ∧
    ∃ m : Bool, AmbientIsotopic (range (polygonMap (K.curve ∘ t))) (torusTrefoil m) := by
  dsimp only
  have eq : (fun i => (a.parameters i : ℝ)) = time ∘ a.index := funext a.cast
  rw [eq]
  obtain ⟨s,i,c,v⟩ := h.inscribed a.found
  exact ⟨s,fun j => (a.cast j).symm ▸ i j,c,vertices_distinct v.1,v⟩

theorem Hit.witness (a : Hit O) (h : Valid K O) : HasCertificate K := by
  obtain ⟨s,i,c,_⟩ := h.inscribed a.found
  exact ⟨_,s,i,c⟩

theorem Valid.reaches_iff (h : Valid K O) : Reaches O ↔ HasCertificate K :=
  ⟨fun r => (search O r).witness h, h.reaches⟩

end Tame.Minor.Search
end

/-! ## Intrexagon.RationalInput -/
section

/-! # Rational intervals for the samples
An oracle may provide rational interval endpoints instead of a centre and
radius. Intervals of width at most 2^(-k) meet the error requirement.
A canonical mathematical oracle exists even for a noncomputable curve.
-/
namespace Tame.Minor.Search
open Filter Topology Set
variable {N k b : ℕ} {j : Fin k → Fin N} {K : Knot} {O : Oracle}

def interval (p q : ℚ) : Bound := ⟨(p+q)/2,(q-p)/2⟩

theorem interval_fits (p q : ℚ) (x : ℝ) :
    (interval p q).Fits x ↔ (p : ℝ) ≤ x ∧ x ≤ (q : ℝ) := by
  simp only [Bound.Fits,interval,abs_le]
  push_cast
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

def Narrow (K : Knot) (O : Oracle) : Prop :=
  ∀ k j c, (O k j c).Fits (K.curve (time j) c) ∧ 2 * ((O k j c).err : ℝ) ≤ 1 / 2^k

theorem Narrow.valid (h : Narrow K O) : Valid K O := by
  intro k j c
  obtain ⟨b,u⟩ := h k j c
  have p : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have l := one_div_le_one_div_of_le (by positivity) p
  exact ⟨b,by linarith [(abs_nonneg _).trans b]⟩

noncomputable def roundOut (k : ℕ) (x : ℝ) : Bound :=
  let f := ⌊x * (2:ℝ)^k⌋
  interval (f / (2:ℚ)^k) (((f:ℚ)+1) / 2^k)

theorem roundOut_ok (k : ℕ) (x : ℝ) :
    (roundOut k x).Fits x ∧ 2 * ((roundOut k x).err : ℝ) = 1 / 2^k := by
  unfold roundOut
  dsimp only
  rw [interval_fits]
  constructor
  · push_cast
    exact ⟨(div_le_iff₀ (by positivity)).mpr (Int.floor_le _),
      (le_div_iff₀ (by positivity)).mpr (Int.lt_floor_add_one _).le⟩
  simp only [interval]
  push_cast
  ring

/-- A mathematical oracle for a general real curve. For execution, one
supplies a computable enclosure routine instead. -/
noncomputable def canonical (K : Knot) : Oracle :=
  fun k j c => roundOut k (K.curve (time j) c)

theorem canonical_narrow (K : Knot) : Narrow K (canonical K) := by
  intro k j c
  obtain ⟨b,l⟩ := roundOut_ok k (K.curve (time j) c)
  exact ⟨b,l.le⟩

theorem canonical_valid (K : Knot) : Valid K (canonical K) := (canonical_narrow K).valid

theorem exists_input (K : Knot) : ∃ O, Valid K O := ⟨_, canonical_valid K⟩

end Tame.Minor.Search
end

/-! ## Intrexagon.Construction -/
section

/-!
# The universal intrexagon construction

The executable part requires only an oracle returning three rational
enclosures at each dyadic parameter. The proofs of nontriviality and
accuracy, and the bound establishing termination, are erased.
-/

namespace Tame
open Set Filter Minor Minor.Search

/-- Strict witnesses occur on all sufficiently fine uniform grids. -/
theorem universal_certified_grids (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    ∀ᶠ n in atTop, CertifiedGrid K n :=
  (universal_certificate K nontrivial).grids

/-- Any accurate sample oracle eventually gives a success at every level. -/
theorem universal_eventual (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve))
    (O : Oracle) (h : Valid K O) :
    ∀ᶠ k in atTop, ∃ j, stage O k = some j :=
  h.eventual (universal_certificate K nontrivial)

theorem universal_termination (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve))
    (O : Oracle) (h : Valid K O) : Reaches O :=
  h.reaches (universal_certificate K nontrivial)

/-- Return a denominator exponent and six indices on the input curve. -/
def construct {K : Knot} (nontrivial : ¬ IsUnknot (range K.curve))
    (O : Oracle) (h : Valid K O) : Hit O :=
  search O (universal_termination K nontrivial O h)

/-- Full specification of the computed sextuple in the original coordinates.
The indices increase in traversal order even if an internal sign test
examines the points in the opposite direction. -/
theorem universal_construction (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve))
    (O : Oracle) (h : Valid K O) :
    let a := construct nontrivial O h
    let t := fun i => (a.parameters i : ℝ)
    StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
    Certified (K.curve ∘ t) ∧ Function.Injective (K.curve ∘ t) ∧
    Function.Injective (polygonMap (K.curve ∘ t)) ∧
    (∃ m : Bool, AmbientIsotopic (range (polygonMap (K.curve ∘ t))) (torusTrefoil m)) ∧
    (∀ k, 3 ≤ k → k < a.level → stage O k = none) ∧
    StrictMono a.index ∧ accept (O a.level ∘ a.index) = true ∧
    ∀ u, StrictMono u → Before u a.index → accept (O a.level ∘ u) = false := by
  let a := construct nontrivial O h
  obtain ⟨s,i,c,d,p,v⟩ := a.correct h
  exact ⟨s,i,c,d,p,v,a.minimal⟩

/-- The geometric existence statement needs no computability hypothesis.
The parameters are rational even when the embedding is noncomputable. -/
theorem universal_rational (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    ∃ u : Fin 6 → ℚ, StrictMono u ∧ (∀ i, u i ∈ Ico 0 1) ∧
      TrefoilHexagon (fun i => K.curve (u i)) := by
  let a := construct nontrivial (canonical K) (canonical_valid K)
  obtain ⟨s,m,_,_,v⟩ := a.correct (canonical_valid K)
  refine ⟨a.parameters,?_,?_,v⟩
  · intro i j ij
    exact Rat.cast_lt.mp (s ij)
  intro i
  have r : (a.parameters i : ℝ) ∈ Ico 0 1 := m i
  exact ⟨Rat.cast_nonneg.mp r.1,by exact_mod_cast r.2⟩

/-- Any wild input terminates directly, with no tame-knot hypothesis. -/
theorem wild_termination (K : Knot) (wild : IsWild K) (O : Oracle) (h : Valid K O) :
    Reaches O :=
  h.reaches (wild_certificate K wild)

/-- The common search of the manuscript, with interval width at most 2⁻ᵏ.
There is no restriction on the speed of the parametrization. -/
theorem common_search (K : Knot) (hyp : IsWild K ∨ (IsTame K ∧ ¬ IsUnknot (range K.curve)))
    (O : Oracle) (h : Narrow K O) :
    ∃ r : Reaches O,
      let t := fun i => ((search O r).parameters i : ℝ)
      StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ CyclicTest (K.curve ∘ t) ∧
      TrefoilHexagon (K.curve ∘ t) := by
  have r := universal_termination K (hyp.elim IsWild.nontrivial And.right) O h.valid
  obtain ⟨s,m,c,_,v⟩ := (search O r).correct h.valid
  exact ⟨r,s,m,(certified_iff_cyclic _).mp c,v⟩

/-- If no stage succeeds for an accurate oracle, the input is an unknot.
There is no assertion here that all unknots fail the search. -/
theorem unknot_of_nontermination (K : Knot) (O : Oracle) (h : Valid K O)
    (fails : ¬ Reaches O) : IsUnknot (range K.curve) :=
  unknot_of_no_certificate K (fun c => fails (h.reaches c))

end Tame
end

/-! ## Intrexagon.RationalPolygon -/
section

/-! # Computing samples for rational polygons

Each edge consumes the same fraction of a period. Integer division gives
the current edge, and the remainder gives the exact position on it.
-/
namespace Tame.Minor.Search.Polygon
open Set

variable {n k : ℕ}
abbrev Vertices (n : ℕ) := Fin (n+3) → Fin 3 → ℚ

def part (n : ℕ) (i : Slots k) : Fin (n+3) :=
  ⟨(n+3)*i.val / 2^k,(Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (Nat.mul_lt_mul_of_pos_left i.isLt (by omega))⟩

def phase (n : ℕ) (i : Slots k) : ℚ :=
  (((n+3)*i.val % 2^k : ℕ) : ℚ) / ((2^k : ℕ) : ℚ)

def readings (v : Vertices n) : Oracle :=
  fun _ i c => ⟨(1-phase n i) * v (part n i) c + phase n i * v (part n i+1) c, 0⟩

theorem phase_mem (n : ℕ) (i : Slots k) : (phase n i : ℝ) ∈ Ico 0 1 := by
  unfold phase
  push_cast
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by
    exact_mod_cast Nat.mod_lt ((n+3)*i.val) (by positivity : 0 < (2:ℕ)^k))⟩

theorem part_phase (n : ℕ) (i : Slots k) :
    (((part n i).val : ℝ) + phase n i) / (n+3:ℝ) = time i := by
  have eq := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod ((n+3)*i.val) (2^k))
  unfold part phase time
  dsimp only
  push_cast at eq ⊢
  field_simp
  linear_combination eq

def Traverses (K : Knot) (p : Fin (n+3) → Space) : Prop :=
  ∀ (i : Fin (n+3)) (s : ℝ), s ∈ Icc (0:ℝ) 1 →
    K.curve (((i.val:ℝ)+s)/(n+3:ℝ)) = edge (p i) (p (i+1)) s

theorem narrow {K : Knot} {p : Fin (n+3) → Space} (v : Vertices n)
    (rep : ∀ i c, (v i c : ℝ) = p i c) (t : Traverses K p) :
    Narrow K (readings v) := by
  intro k i c
  have m := phase_mem n i
  have r := t (part n i) (phase n i) ⟨m.1,m.2.le⟩
  rw [part_phase] at r
  rw [r]
  simp only [Bound.Fits,readings,edge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  push_cast
  simp [rep]

theorem realizes {p : Fin (n+3) → Space} (v : Vertices n)
    (rep : ∀ i c, (v i c : ℝ) = p i c) (inj : Function.Injective (polygonMap p)) :
    ∃ K : Knot, range K.curve = range (polygonMap p) ∧ Traverses K p ∧
      Valid K (readings v) := by
  obtain ⟨K,r,t⟩ := polygon_knot p inj
  exact ⟨K,r,t,(narrow v rep t).valid⟩

end Tame.Minor.Search.Polygon
end

/-! ## Intrexagon.RationalOutput -/
section

/-! # Exact output coordinates for a rational polygon -/
namespace Tame.Minor.Search.Polygon
open Set
variable {n : ℕ}

noncomputable def realPoint (p : Fin 3 → ℚ) : Space :=
  WithLp.toLp 2 (fun i => (p i : ℝ))

/-- Edge index and fractional position on that edge, starting at zero. -/
def positions {v : Vertices n} (a : Hit (readings v)) (i : Fin 6) : Fin (n+3) × ℚ :=
  (part n (a.index i), phase n (a.index i))

/-- Exact coordinates of the six output points, in traversal order. -/
def points (v : Vertices n) (a : Hit (readings v)) : Block ℚ :=
  fun i c => (readings v a.level (a.index i) c).mid

theorem points_eq {v : Vertices n} (a : Hit (readings v)) (i : Fin 6) :
    realPoint (points v a i) = edge (realPoint (v (positions a i).1))
      (realPoint (v ((positions a i).1 + 1))) (positions a i).2 := by
  ext c
  simp [points,positions,readings,realPoint,edge]

theorem positions_ordered {v : Vertices n} (a : Hit (readings v)) :
    StrictMono (fun i => ((positions a i).1.val : ℚ) + (positions a i).2) := by
  intro i j ij
  have r := time_mono a.level (a.minimal.2.1 ij)
  rw [← part_phase n,← part_phase n (a.index j),
    div_lt_div_iff_of_pos_right (by positivity)] at r
  simp only [positions]
  exact_mod_cast r

theorem positions_valid {v : Vertices n} (a : Hit (readings v)) (i : Fin 6) :
    (positions a i).2 ∈ Ico (0:ℚ) 1 := by
  have m := phase_mem n (a.index i)
  simp only [positions,mem_Ico]
  exact ⟨Rat.cast_nonneg.mp m.1,by exact_mod_cast m.2⟩

theorem points_on_input {v : Vertices n} (a : Hit (readings v)) (i : Fin 6) :
    realPoint (points v a i) ∈ range (polygonMap (realPoint ∘ v)) := by
  rw [points_eq]
  exact ⟨((positions a i).1,⟨_, phase_mem n (a.index i)⟩),rfl⟩

/-- A hit certifies its output even before one has proved simplicity of
the input polygon. Simplicity and nontriviality guarantee termination. -/
theorem points_correct {v : Vertices n} (a : Hit (readings v)) :
    Certified (realPoint ∘ points v a) ∧ TrefoilHexagon (realPoint ∘ points v a) := by
  have r : Reads ⊥ (fun _ => readings v a.level ∘ a.index) (realPoint ∘ points v a) := by
    intro i c
    apply Tracks.fixed
    simp [Bound.Fits,points,realPoint,readings]
  have cert := r.sound 0 a.minimal.2.2.1
  exact ⟨cert,cert.trefoil⟩

end Tame.Minor.Search.Polygon
end

/-! ## Intrexagon.PolygonConstruction -/
section

/-! # Constructing an inscribed trefoil from rational polygon vertices
The vertices may have arbitrary collinearities subject to simplicity.
The executable output gives the edges, fractions and exact coordinates.
-/
namespace Tame.Minor.Search.Polygon
open Set
variable {n : ℕ}

theorem terminates (v : Vertices n)
    (simple : Function.Injective (polygonMap (realPoint ∘ v)))
    (nontrivial : ¬ IsUnknot (range (polygonMap (realPoint ∘ v)))) :
    Reaches (readings v) := by
  obtain ⟨K,g,_,h⟩ := realizes v (fun _ _ => rfl) simple
  exact universal_termination K (by rwa [g]) _ h

def constructPolygon (v : Vertices n)
    (simple : Function.Injective (polygonMap (realPoint ∘ v)))
    (nontrivial : ¬ IsUnknot (range (polygonMap (realPoint ∘ v)))) :
    Hit (readings v) :=
  search (readings v) (terminates v simple nontrivial)

/-- The positions are measured from zero on each outgoing edge. The
ordering is by edge number plus fractional distance along the edge. -/
theorem polygon_construction (v : Vertices n)
    (simple : Function.Injective (polygonMap (realPoint ∘ v)))
    (nontrivial : ¬ IsUnknot (range (polygonMap (realPoint ∘ v)))) :
    let a := constructPolygon v simple nontrivial
    StrictMono (fun i => ((positions a i).1.val : ℚ) + (positions a i).2) ∧
    (∀ i, (positions a i).2 ∈ Ico (0:ℚ) 1) ∧
    (∀ i, realPoint (points v a i) ∈ range (polygonMap (realPoint ∘ v))) ∧
    Certified (realPoint ∘ points v a) ∧ TrefoilHexagon (realPoint ∘ points v a) := by
  let a := constructPolygon v simple nontrivial
  exact ⟨positions_ordered a,positions_valid a,points_on_input a,points_correct a⟩

end Tame.Minor.Search.Polygon
end

/-! ## Tame.Reference -/
section

/-!
# Rational reference hexagon

The cyclic order identifies the six rational points with the reference
model. The sector inequalities imply the minor signs used for embeddedness.
-/
namespace Tame.Lift
open Model Set
noncomputable section

def sample : Fin 6 → Space
  | 0 => !₂[0,0,1]
  | 1 => !₂[0,0,-1]
  | 2 => !₂[2,7/40,9/10]
  | 3 => !₂[1,-1/2,0]
  | 4 => !₂[1,1/2,0]
  | 5 => !₂[2,-7/40,-9/10]

theorem sample_model : sample =
    fun i => modelSpaceVertex (1/2) (V (1/10) (1/20) 2) (D (1/10) (1/20) 2) (cyclicIndex i) := by
  funext i
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [sample,modelSpaceVertex,toSpace,cyclicIndex,vertex,V,D,ξ]

theorem sample_embedded : Function.Injective (polygonMap sample) := by
  rw [sample_model]
  refine ordered_embedded (b := 2) (d := 2) (by norm_num) (by norm_num) (Sectors.ordered ?_)
  rw [changed_nominal _ _ _ _ _ (by norm_num) (by norm_num)]
  apply sectors <;> norm_num

end
end Tame.Lift
end

/-! ## Intrexagon.RationalExample -/
section

/-! # A verified executable example on the reference trefoil

The input is obtained by sampling the equal-time polygon. It agrees at
every dyadic parameter with a continuously embedded circle. A separate
geometric certificate proves termination without evaluating the search.
-/
namespace Tame.Minor.Search.Example
open Set Polygon Lift Model

def table : Vertices 3 :=
  ![![0,0,1],![0,0,-1],![2,7/40,9/10],![1,-1/2,0],![1,1/2,0],![2,-7/40,-9/10]]

theorem table_eq (i : Fin 6) (c : Fin 3) : (table i c : ℝ) = sample i c := by
  fin_cases i <;> fin_cases c <;> norm_num [table,sample]

theorem vertices : Certified sample := by
  rw [sample_model]
  apply model_certificate (b := 2) (d := 2) (by norm_num) (by norm_num)
  rw [changed_nominal _ _ _ _ _ (by norm_num) (by norm_num)]
  apply sectors <;> norm_num

theorem example_curve :
    ∃ K : Knot, range K.curve = range (polygonMap sample) ∧
      Valid K (readings table) ∧ HasCertificate K := by
  obtain ⟨K,g,t,h⟩ := realizes table table_eq sample_embedded
  let u (i : Fin 6) : ℝ := i.val / 6
  have e : K.curve ∘ u = sample := by
    funext i
    have z := t i 0 (by simp)
    norm_num [edge_zero] at z
    exact z
  refine ⟨K,g,h,u,?_,?_,by rw [e]; exact vertices⟩
  · intro i j ij
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 6)).mpr
      (by exact_mod_cast Fin.lt_def.mp ij)
  intro i
  exact ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),
    (div_lt_one (by norm_num : (0:ℝ) < 6)).mpr (by exact_mod_cast i.isLt)⟩

theorem terminates : Reaches (readings table) := by
  obtain ⟨_,_,v,c⟩ := example_curve
  exact v.reaches c

def result := search (readings table) terminates

theorem example_inscription :
    ∃ K : Knot, range K.curve = range (polygonMap sample) ∧
      let t := fun i => (result.parameters i : ℝ)
      StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ TrefoilHexagon (K.curve ∘ t) := by
  obtain ⟨K,g,h,_⟩ := example_curve
  obtain ⟨s,m,_,_,v⟩ := result.correct h
  exact ⟨K,g,s,m,v⟩

theorem example_points : TrefoilHexagon (realPoint ∘ points table result) :=
  (points_correct result).2

end Tame.Minor.Search.Example
end

/-! ## Intrexagon.RoundObstruction -/
section

/-! # Why the hypothesis on the input is necessary
The round circle is a valid continuous knot. On that input every base
determinant vanishes, so no accurate oracle can ever pass the search.
-/
namespace Tame.Minor.Search
open Set Real
noncomputable section

def roundParam (t : ℝ) : Space :=
  !₂[cos (2*π*t),sin (2*π*t),0]

def unitCircle : Knot where
  curve := roundParam
  periodic := by
    intro x
    simp [roundParam,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]
  continuous := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  embedded := by
    intro x hx y hy e
    have a : cos (2*π*x) = cos (2*π*y) := congrArg (fun p : Space => p 0) e
    have b : sin (2*π*x) = sin (2*π*y) := congrArg (fun p : Space => p 1) e
    have lt (x y : ℝ) (l : x ∈ Ico 0 1) (r : y ∈ Ico 0 1) : 2*π*x - 2*π*y < 2*π := by
      rw [← mul_sub]
      exact (mul_lt_iff_lt_one_right two_pi_pos).mpr (by linarith [l.2,r.1])
    have d : 2*π*x - 2*π*y = 0 := by
      apply (cos_eq_one_iff_of_lt_of_lt (by linarith [lt y x hy hx]) (lt x y hx hy)).mp
      rw [cos_sub,a,b]
      nlinarith [sin_sq_add_cos_sq (2*π*y)]
    exact mul_left_cancel₀ two_pi_pos.ne' (sub_eq_zero.mp d)

theorem unitCircle_range : range unitCircle.curve = roundCircle := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨2*π*t,rfl⟩
  rintro _ ⟨t,rfl⟩
  refine ⟨t/(2*π),?_⟩
  simp [unitCircle,roundParam,mul_div_cancel₀ _ two_pi_pos.ne']

theorem no_test_of_flat {P : Fin 6 → Space} (h : ∀ i, P i 2 = 0) :
    ¬ Test (ordinary P) := by
  intro t
  apply t.independent
  rw [base,← signed_volume]
  simp [volume,diff,h]

theorem unitCircle_no_certificate : ¬ HasCertificate unitCircle := by
  rintro ⟨t,_,_,h|h⟩
  · exact no_test_of_flat (fun _ => rfl) h
  exact no_test_of_flat (fun _ => rfl) h

theorem unitCircle_all_stages (O : Oracle) (h : Valid unitCircle O) (k : ℕ) :
    stage O k = none := by
  cases e : stage O k with
  | none => rfl
  | some a =>
    obtain ⟨s,i,c,_⟩ := h.inscribed e
    exact (unitCircle_no_certificate ⟨_,s,i,c⟩).elim

end
end Tame.Minor.Search
end

end
