module

public import Intrexagon.PlaneEscape

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord
open scoped NNReal
noncomputable section

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {K : Knot} {J : Camera}
  {p : Y} {S T : Set ℝ} {M : ℝ≥0}

theorem whole_front (c : Continuous ξ) (cp : IsCompact S)
    (good : ∀ i ∈ S, front J K (ξ p) i) :
    ∀ᶠ q in 𝓝 p, ∀ i ∈ S, front J K (ξ q) i :=
  cp.eventually_forall_of_forall_eventually fun i mi =>
    ((good i mi).near ((c.tendsto p).comp (continuous_fst.tendsto (p,i)))
      (continuous_snd.tendsto (p,i))).1

theorem bound_close (c : Continuous ξ)
    (a : p ∈ closure {q | BoundOn J K (ξ q) M S T})
    (l : ∀ i ∈ S, front J K (ξ p) i) (r : ∀ j ∈ T, front J K (ξ p) j) :
    BoundOn J K (ξ p) M S T := by
  intro i mi j mj
  have fi := ((l _ mi).near (c.tendsto p) tendsto_const_nhds).2.2
  have fj := ((r _ mj).near (c.tendsto p) tendsto_const_nhds).2.2
  exact le_of_tendsto_of_tendsto_of_frequently (fi.snd_nhds.sub fj.snd_nhds)
    ((fi.fst_nhds.sub fj.fst_nhds).abs.const_mul (M:ℝ))
    ((mem_closure_iff_frequently.mp a).mono fun _ h => h _ mi _ mj)

theorem keep_bound (J : Camera) (K : Knot) (c : Continuous ξ) (M : ℝ≥0) (S T : Set ℝ) :
    ∀ᶠ p in residual Y, Patch J K (ξ p) M S T →
      ∀ᶠ q in 𝓝 p, BoundOn J K (ξ q) M S T := by
  let E := {q | BoundOn J K (ξ q) M S T}
  filter_upwards [Generic.persists (isClosed_closure (s := E))] with p a h
  have ep : p ∈ E := fun i mi j mj => (h.first i mi).self_of_nhds j mj
  filter_upwards [a (subset_closure ep),whole_front c h.cs h.ls,whole_front c h.ct h.lt]
    with q e l r
  exact bound_close c e l r

abbrev BoxCode := ℚ × ℚ

def times (b : BoxCode) := Icc (b.1:ℝ) (b.2:ℝ)

theorem inner_box {i : ℝ} {A : Set ℝ} (m : A ∈ 𝓝 i) :
    ∃ b : BoxCode, times b ∈ 𝓝 i ∧ times b ⊆ interior A := by
  obtain ⟨l,r,⟨li,ir⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr m))
  obtain ⟨u,lu,ui⟩ := exists_rat_btwn li
  obtain ⟨w,iw,wr⟩ := exists_rat_btwn ir
  exact ⟨(u,w),Icc_mem_nhds ui iw,(Icc_subset_Ioo lu wr).trans sub⟩

def regular (J : Camera) (K : Knot) (ξ : Y → ℝ) (p : Y) :=
  ∀ (i : ℕ) (a b : BoxCode), Patch J K (ξ p) (i:ℝ≥0) (times a) (times b) →
    ∀ᶠ q in 𝓝 p, BoundOn J K (ξ q) i (times a) (times b)

theorem regular_generic (J : Camera) (K : Knot) (c : Continuous ξ) :
    ∀ᶠ p in residual Y, regular J K ξ p := by
  unfold regular
  exact eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun a =>
    eventually_countable_forall.mpr fun b => keep_bound J K c i (times a) (times b)

end
end Tame.Graph

end
