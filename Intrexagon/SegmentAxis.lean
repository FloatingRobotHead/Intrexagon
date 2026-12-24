module

public import Intrexagon.EnterBody

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p i j L R h : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U P Q : Pt}

theorem trace_distinct (w : LineLaw J K p m) (nz : V ≠ 0)
    (ord : V.2 = 0 → ¬ Distinguished J K p m U.2)
    (fi : front J K p i) (fj : front J K p j) (ij : i < j) (ji : j < i+1)
    (on : det V (proj J K p i - U) = 0)
    (a : TraceOf (fun x => det V (proj J K p x - U) = 0) i)
    (b : TraceOf (fun x => det V (proj J K p x - U) = 0) j) :
    proj J K p i ≠ proj J K p j := by
  intro eq
  have k : V.2 = 0 ∧ Distinguished J K p m (ordinate J K p i) := by
    rcases (alt_ne_of_lt w.faithful fi fj ij ji eq).lt_or_gt with x|x
    · have f : Bond J K p i j := ⟨fi,fj,eq,x⟩
      rw [f.on]
      exact w.traced f nz (by rwa [← eq]) a b
    exact w.traced (show Bond J K p j i from ⟨fj,fi,eq.symm,x⟩) nz on b a
  have vx : V.1 ≠ 0 := fun z => nz (Prod.ext z k.1)
  have y : ordinate J K p i = U.2 := sub_eq_zero.mp (det_horizontal vx k.1 on)
  exact ord k.1 (y ▸ k.2)

theorem line_inj (w : LineLaw J K p m) (nz : V ≠ 0)
    (ord : V.2 = 0 → ¬ Distinguished J K p m U.2) (lr : L < R) (rl : R < L+1)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (on : ∀ i ∈ Icc L R, det V (proj J K p i - U) = 0) :
    InjOn (proj J K p) (Icc L R) := by
  have h (i) (mi : i ∈ Icc L R) := trace_Ioo lr
    (fun k mk => on k (Ioo_subset_Icc_self mk)) mi
  have a {i j} (x : i ∈ Icc L R) (y : j ∈ Icc L R) (d : i < j) :=
    trace_distinct w nz ord (live i x) (live j y) d
      (y.2.trans_lt (rl.trans_le (add_le_add_left x.1 1))) (on _ x) (h _ x) (h _ y)
  intro i x j y e
  exact le_antisymm (le_of_not_gt (fun z => a y x z e.symm)) (le_of_not_gt (fun z => a x y z e))

theorem along_inj (n : V ≠ 0) (a : det V (P-U) = 0) (b : det V (Q-U) = 0)
    (e : along V U P = along V U Q) : P = Q := by
  apply coordinates n (T := Q)
  · unfold along at *
    linarith
  exact det_rev ((det_shift b _).trans a)

theorem segment_cover (w : LineLaw J K p m) (nz : V ≠ 0)
    (ord : ¬ Distinguished J K p m (ordinate J K p b))
    (mb : b ∈ Ioo L R) (rl : R < L+1)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (on : ∀ i ∈ Icc L R, det V (proj J K p i - proj J K p b) = 0) :
    ∀ᶠ P in 𝓝 (proj J K p b), det V (P - proj J K p b) = 0 →
      ∃ i ∈ Icc L R, proj J K p i = P := by
  have x := line_inj w nz (fun _ => ord) (mb.1.trans mb.2) rl live on
  have ca : Continuous (along V (proj J K p b)) := by unfold along; fun_prop
  have cf : ContinuousOn (proj J K p) (Icc L R) :=
    fun _ m => (view_ct (live _ m)).continuousWithinAt
  have y := interval_cover (ca.comp_continuousOn cf)
    (fun i a j c e => x a c (along_inj nz (on _ a) (on _ c) e)) mb
  filter_upwards [(ca.tendsto (proj J K p b)).eventually y] with P m k
  obtain ⟨i,mi,g⟩ := m
  exact ⟨i,mi,along_inj nz (on _ mi) k g⟩

end
end Tame.Level

end
