module

public import FullTuples
public import GridKernel
public import LinePieces
public import PlanePieces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

theorem CompletedForward.distinct (h : CompletedForward K hw hs x) :
    Function.Injective (vertices K w x) := by
  obtain ⟨a,b,ord,width,_⟩ := h
  let t := orderedTimes hw hs x a b
  have ne (i j : Fin 6) (ij : i < j) : K.curve (t i) ≠ K.curve (t j) :=
    knot_distinct K (ord ij) (by
      exact lt_of_le_of_lt (ord.monotone (show j ≤ 5 from Fin.le_last _))
        (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) _)))
  have inj : Function.Injective frameIndex := by decide
  intro i j eq
  rw [← six_frame K hw hs x a b i,← six_frame K hw hs x a b j] at eq
  apply inj
  rcases lt_trichotomy (frameIndex i) (frameIndex j) with l|e|l
  · exact (ne _ _ l eq).elim
  · exact e
  exact (ne _ _ l eq.symm).elim

theorem CompletedForward.on_line (co : CompletedForward K hw hs x) (j : Fin 4) :
    vertices K w x j ∈ through K (wz K hw hs x) := by
  obtain ⟨a,b,h⟩ := co
  rw [← six_frame K hw hs x a b j]
  exact h.2.2.2.1 _

theorem CompletedForward.same_height (co : CompletedForward K hw hs x)
    {i j : Fin 4} (ij : i ≠ j) (H : Space →ₗ[ℝ] ℝ) {d : ℝ}
    (a : H (vertices K w x i) = d) (b : H (vertices K w x j) = d) (k : Fin 4) :
    H (vertices K w x k) = d :=
  (height_on_line (co.on_line i) (co.on_line j) (co.distinct.ne ij) H
    (b.trans a.symm) (co.on_line k)).trans a

open scoped RealInnerProductSpace in

theorem CompletedForward.projection (co : CompletedForward K hw hs x) :
    let p := innerₗ Space (vertices K w x 2 - vertices K w x 0)
    p (vertices K w x 0) < p (vertices K w x 2) ∧ InjOn p (through K (wz K hw hs x)) := by
  intro p
  have pos : p (vertices K w x 0) < p (vertices K w x 2) := by
    rw [← sub_pos,← map_sub]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr (co.distinct.ne (by decide)))
  refine ⟨pos,fun a ha b hb eq => ?_⟩
  by_contra ne
  have all := @height_on_line _ _ _ _ ha hb ne p eq.symm
  exact pos.ne ((all (co.on_line 0)).trans (all (co.on_line 2)).symm)

theorem isOpen_flat (K : Knot) (τ w : ℝ) : IsOpen {x : FrameBase τ | FlatFrame K w x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨H,d,hn,h⟩
  have m : ∀ᶠ y in 𝓝 x, ∀ j,
      clock w y j ∈ interior (K.curve ⁻¹' {z | H z = d}) :=
    Filter.eventually_all.mpr fun j => (clock_continuous w j).continuousAt
      (isOpen_interior.mem_nhds (h j))
  exact m.mono fun _ e => ⟨H,d,hn,e⟩

theorem light_fiber {A : Set (FrameBase τ)}
    (comp : ∀ x ∈ A, CompletedForward K hw hs x)
    (act : ∀ x ∈ A, ∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)))
    (i : FramePair) (u v : ℝ) :
    IsTotallyDisconnected {x ∈ A | clock w x i.val.1 = u ∧ clock w x i.val.2 = v} := by
  let L := axisLine (K.curve u) (K.curve v - K.curve u)
  apply disconnected_clocks hs
  intro j
  apply fixed_clock K (axisLine_closed (K.curve u) (K.curve v - K.curve u))
  rintro z ⟨az,hu,hv⟩
  have on (k) := K.activeImage_subset (axisLine_closed _ _) (act z az k)
  have eq : L = through K (wz K hw hs z) := by
    unfold L
    rw [← hu,← hv,clock_vertices,clock_vertices]
    exact chord_line (on _) (on _) ((comp z az).distinct.ne i.property)
  change _ ∈ K.activeImage L
  rw [eq]
  exact act z az j

end
