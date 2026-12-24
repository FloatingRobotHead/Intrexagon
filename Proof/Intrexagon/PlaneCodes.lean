module

public import Intrexagon.ViewFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def area (L Y : ℝ → ℝ) (a b c : ℝ) :=
  (L a - L c) * (Y b - Y c) - (L b - L c) * (Y a - Y c)

abbrev PlaneCode := ℚ × ℚ × ℚ

def traceLine (X L Y : ℝ → ℝ) (t : ℝ) (e : PlaneCode) : Line :=
  let a := (e.1:ℝ)
  let b := (e.2.1:ℝ)
  let c := (e.2.2:ℝ)
  let Δ := area L Y a b c
  let x := area X Y a b c / Δ
  let k := area L X a b c / Δ
  (x,X a - x * L a - k * (Y a - Y t))

def Avoid (J : Camera) (K : Knot) (p t : ℝ) :=
  ∀ e, value (J.X ∘ K.curve) (J.L ∘ K.curve)
    (traceLine (J.X ∘ K.curve) (J.L ∘ K.curve) (J.Y ∘ K.curve) t e) p ≠ 0

variable {X L Y : ℝ → ℝ} {J : Camera} {K : Knot} {p t a b c : ℝ} {C : Set ℝ}

theorem avoid_generic
    (miss : ∀ x m w : ℝ, Dense {p : C | J.X (K.curve p) - x * J.L (K.curve p) -
        m * J.Y (K.curve p) ≠ w}) :
    ∀ᶠ q : C in residual C, Avoid J K q q := by
  unfold Avoid
  refine eventually_countable_forall.mpr fun e => ?_
  let X := J.X ∘ K.curve
  let L := J.L ∘ K.curve
  let Y := J.Y ∘ K.curve
  let i := (e.1 : ℝ)
  let j := (e.2.1 : ℝ)
  let k := (e.2.2 : ℝ)
  let x := area X Y i j k / area L Y i j k
  let m := area L X i j k / area L Y i j k
  have h := K.continuous
  filter_upwards [residual_of_dense_open (isOpen_ne_fun (by fun_prop) continuous_const)
    (miss x m (X i - x * L i - m * Y i))] with q ne
  intro eq
  apply ne
  change X q - x * L q - m * Y q = X i - x * L i - m * Y i
  change X q - x * L q - (X i - x * L i - m * (Y i - Y q)) = 0 at eq
  linear_combination eq

theorem Family.avoid (a : Family J K t C) :
    ∀ᶠ q : C in residual C, Avoid J K q t := by
  unfold Avoid
  refine eventually_countable_forall.mpr fun e => ?_
  have h := K.continuous
  exact residual_of_dense_open (isOpen_ne_fun (by unfold value; fun_prop) continuous_const)
    (a.misses _)

theorem Avoid.back (h : Avoid J K p t) : Avoid J K.back (-p) (backwards t) := by
  rintro ⟨i,j,k⟩
  simpa [traceLine,area,Function.comp_apply,Knot.back,backwards,K.periodic t,value] using h (-i,-j,-k)

def TraceOf (E : ℝ → Prop) (a : ℝ) := ∃ᶠ u in 𝓝 a, ∀ᶠ w in 𝓝 u, E w

variable {E F : ℝ → Prop}

theorem trace_here (h : ∀ᶠ u in 𝓝 a, E u) : TraceOf E a :=
  h.eventually_nhds.frequently

theorem trace_Ioo (lt : a < b) (h : ∀ i ∈ Ioo a b, E i) {i : ℝ} (hi : i ∈ Icc a b) :
    TraceOf E i := by
  have r : i ∈ closure (Ioo a b) := by rwa [closure_Ioo lt.ne]
  apply (mem_closure_iff_frequently.mp r).mono
  exact fun _ u => (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds u)).mono h

theorem trace_between (ab : a < b) (bc : b < c) :
    TraceOf (fun i => i ∈ Ioo a c) a ∧ TraceOf (fun i => i ∈ Ioo a c) b ∧
    TraceOf (fun i => i ∈ Ioo a c) c :=
  let u (i : ℝ) := trace_Ioo (i := i) (ab.trans bc) (E := fun i => i ∈ Ioo a c) fun _ m => m
  ⟨u a ⟨le_rfl,(ab.trans bc).le⟩,u b ⟨ab.le,bc.le⟩,u c ⟨(ab.trans bc).le,le_rfl⟩⟩

theorem TraceOf.mono (h : TraceOf E a) (q : ∀ u, E u → F u) : TraceOf F a :=
  Frequently.mono h fun _ v => v.mono q

theorem TraceOf.rational (h : TraceOf E a) (f : ∀ᶠ u in 𝓝 a, F u) :
    ∃ i : ℚ, E i ∧ F i := by
  obtain ⟨_,v,u⟩ := (Frequently.and_eventually h f.eventually_nhds).exists
  obtain ⟨l,r,⟨lx,xr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v.and u)
  obtain ⟨i,li,ir⟩ := exists_rat_btwn (lx.trans xr)
  exact ⟨i,sub ⟨li,ir⟩⟩

theorem trace_area (cl : Continuous L) (cy : Continuous Y) (nz : area L Y a b c ≠ 0)
    (a' : TraceOf E a) (b' : TraceOf E b) (c' : TraceOf E c) :
    ∃ i j k : ℚ, E i ∧ E j ∧ E k ∧ area L Y i j k ≠ 0 := by
  have ca : Continuous (fun x => area L Y x b c) := by unfold area; fun_prop
  obtain ⟨i,hi,ni⟩ := a'.rational ((ca.tendsto _).eventually (eventually_ne_nhds nz))
  have cb : Continuous (fun x => area L Y i x c) := by unfold area; fun_prop
  obtain ⟨j,hj,nj⟩ := b'.rational ((cb.tendsto _).eventually (eventually_ne_nhds ni))
  have cc : Continuous (fun x => area L Y i j x) := by unfold area; fun_prop
  obtain ⟨k,hk,nk⟩ := c'.rational ((cc.tendsto _).eventually (eventually_ne_nhds nj))
  exact ⟨i,j,k,hi,hj,hk,nk⟩

theorem Avoid.trace (av : Avoid J K p p)
    (nz : area (J.L ∘ K.curve) (J.Y ∘ K.curve) a b c ≠ 0)
    (a' : TraceOf E a) (b' : TraceOf E b) (c' : TraceOf E c)
    {x m : ℝ} (eq : ∀ u, E u → J.X (ray K p u) = x * J.L (ray K p u) + m * J.Y (ray K p u)) :
    False := by
  let X := J.X ∘ K.curve
  let L := J.L ∘ K.curve
  let Y := J.Y ∘ K.curve
  obtain ⟨i,j,k,hi,hj,hk,d⟩ := trace_area (J.L.continuous.comp K.continuous)
    (J.Y.continuous.comp K.continuous) nz a' b' c'
  let w := X p - x * L p - m * Y p
  have g (u : ℝ) (hu : E u) : X u = x * L u + m * Y u + w := by
    have e := eq _ hu
    simp only [X,L,Y,w,Function.comp_apply,ray,map_sub] at e ⊢
    linear_combination e
  have sx : area X Y i j k / area L Y i j k = x := by
    rw [div_eq_iff d]
    unfold area
    rw [g _ hi,g _ hj,g _ hk]
    ring
  have sm : area L X i j k / area L Y i j k = m := by
    rw [div_eq_iff d]
    unfold area
    rw [g _ hi,g _ hj,g _ hk]
    ring
  apply av (i,j,k)
  change X p - (area X Y i j k / area L Y i j k) * L p -
    (X i - (area X Y i j k / area L Y i j k) * L i -
    (area L X i j k / area L Y i j k) * (Y i - Y p)) = 0
  rw [sx,sm]
  have g' := g _ hi
  unfold w at g'
  linear_combination -g'

end
end Tame.Level

end
