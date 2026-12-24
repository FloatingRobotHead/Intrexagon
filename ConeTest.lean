module

public import StrictSplit
public import SignedCone
public import ConeActive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Split Lift Model
noncomputable section

structure ConeTest (K : Knot) where
  τ : ℝ
  w : ℝ
  ρ : ℝ
  σ : ℝ
  c : ℝ
  η : ℝ
  p : ℝ
  μ : ℝ
  κ : Time
  hw : 0 < w
  hs : w < 1/2
  ht : 0 < τ
  hc : 0 < c
  he : 0 < η
  E : Errors τ
  ce : ∀ i, Continuous (E i).uncurry
  C : Bool → FrameBase τ → ℝ
  cc : ∀ i, Continuous (C i)
  level : PairLevel

namespace ConeTest
variable {K : Knot} (D : ConeTest K)

def S := RawTest K D.hw D.hs D.ρ D.σ D.c D.η D.p D.μ D.κ D.E D.C D.level
def B := vertices K D.w '' (Prod.fst '' D.S)
def base (z : D.S) : D.B := ⟨vertices K D.w z.val.1,_,⟨_,z.property,rfl⟩,rfl⟩

theorem base_cont : Continuous D.base :=
  ((vertices_continuous K D.w).comp continuous_subtype_val.fst).subtype_mk _

theorem compact : IsCompact D.S :=
  raw_compact K D.ht D.hw D.hs D.ρ D.σ D.hc D.η D.p D.μ D.κ D.E D.ce D.C D.cc D.level

theorem bcompact : IsCompact D.B :=
  (D.compact.image continuous_fst).image (vertices_continuous K D.w)

def value (i : Bool) (z : TestPoint D.τ) := if i then z.2.2.2.2 else z.2.2.2.1

theorem value_cont (i : Bool) : Continuous (D.value i) := by
  cases i
  · exact continuous_snd.snd.snd.fst
  · exact continuous_snd.snd.snd.snd

def scale (i : Bool) (v : FourPoints) (r : ℝ) :=
  station D.c (v 0) (v 1) (v 2) (leanU D.κ i) r

theorem scale_cont (i : Bool) : Continuous (D.scale i).uncurry := by
  have hv (j : Fin 4) : Continuous (fun z : FourPoints × ℝ => z.1 j) :=
    (continuous_apply j).comp continuous_fst
  exact continuous_const.add (continuous_snd.div
    (continuous_const.max (vector_cont (hv 0) (hv 1) (hv 2) continuous_const).norm)
    (fun _ => (lt_of_lt_of_le D.hc (le_max_left _ _)).ne'))

abbrev Field := Bool → FourPoints × ℝ → Space

def moved (F : Field) (ε : ℝ) (i : Bool) (x : FrameBase D.τ) (r : ℝ) :=
  pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x r - ε • F i (vertices K D.w x,r)

def shifted (F : Field) (ε : ℝ) : Set (TestPoint D.τ) :=
  contactSet K D.hw D.hs D.ρ D.σ D.C D.level (D.moved F ε)

theorem hit_window {F : Field} {ε : ℝ} {z : TestPoint D.τ} (hz : z ∈ D.shifted F ε) :
    z ∈ testWindow K D.τ :=
  ⟨mem_univ _,mem_univ _,mem_univ _,hz.2.2.2.1,hz.2.2.2.2.1⟩

def Real (z : TestPoint D.τ) :=
  Realized K D.hw D.hs D.σ D.c D.p D.μ D.κ D.E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def strict (z : TestPoint D.τ) :=
  StrictAt K D.hw D.hs D.c D.η D.p D.μ D.κ D.E z

def distAt (i : Bool) (z : TestPoint D.τ) :=
  D.scale i (vertices K D.w z.1) (D.value i z)

def sample (i : Bool) (z : TestPoint D.τ) :=
  nominal D.c D.μ D.κ i (vertices K D.w z.1) (D.value i z) + D.E i z.1 (D.value i z)

def cols (z : TestPoint D.τ) := signedCols D.p (D.distAt false z) (D.distAt true z)
  (D.sample false z) (D.sample true z)

def time (z : TestPoint D.τ) (k : Fin 6) := timesOf D.hw D.hs z (modelToCyclic k)

def cone (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (z : TestPoint D.τ) (v : ℝ × ℝ) :=
  Displacement.InCone (D.cols z)
    (fun k => Displacement.upAt (fun s => H (K.curve s) - d) (D.time z k))
    (fun k => Displacement.downAt (fun s => H (K.curve s) - d) (D.time z k)) v

structure Regular : Prop where
  real : ∀ z ∈ D.S, D.Real z
  interior : ∀ z ∈ D.S, D.strict z
  sparse : ∀ z ∈ D.S, SparsePlane K (timesOf D.hw D.hs z)
  good : ∀ z ∈ D.S, GoodRear K D.hw D.hs z.1

def target (H : Space →ₗ[ℝ] ℝ) (F : Field) (z : TestPoint D.τ) : ℝ × ℝ :=
  (H (F false (vertices K D.w z.1,D.value false z)) / D.distAt false z,
   H (F true (vertices K D.w z.1,D.value true z)) / D.distAt true z)

end ConeTest
end
end Tame.Ray.Box

end
