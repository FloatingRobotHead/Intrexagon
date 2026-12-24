module

public import RowData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem rear_growth (z : (A.test m n k).S) :
    ∃ b : LineParam, |increase K b (A.clock6 z 3) (A.clock6 z 4 - A.clock6 z 3)| ≤
      2 * rate A.H m := by
  let D := A.test m n k
  let x := z.val.1
  let g := growth K D.hw D.hs x true
  let c := D.C true x
  have eq : g * c = rate A.H m :=
    (z.property.1 true).trans ((congrFun (A.control.levels _) true).trans
      (tripleLevels_second _ _ _ _))
  have cb : c ∈ Icc (3/4:ℝ) (5/4) := (A.control.marked _).bc true x
  refine ⟨wz K D.hw D.hs x,?_⟩
  rw [show A.clock6 z 4 - A.clock6 z 3 = gap D.w x true from add_sub_cancel_left _ _]
  exact (small_increase eq cb (rate_pos A.pos m) (ε := 2 * rate A.H m) (by linarith)).le

theorem rear_growth_limit {x y e : ℕ → ℝ} {a b δ : ℝ}
    (cx : Tendsto x atTop (𝓝 a)) (cy : Tendsto y atTop (𝓝 b)) (ce : Tendsto e atTop (𝓝 δ))
    (good : ∀ i, ∃ l : LineParam, |increase K l (x i) (y i - x i)| ≤ e i) :
    ∃ l : LineParam, |increase K l a (b-a)| ≤ δ := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  choose l hl using good
  obtain ⟨p,φ,mono,lim⟩ := CompactSpace.tendsto_subseq l
  have cont := increase_cont (K := K) (continuous_fst (X := LineParam) (Y := ℝ × ℝ))
    continuous_snd.fst (continuous_snd.snd.sub continuous_snd.fst)
  have cv := (cont.tendsto (p,a,b)).comp
    (lim.prodMk_nhds ((cx.prodMk_nhds cy).comp mono.tendsto_atTop))
  exact ⟨p,le_of_tendsto_of_tendsto' cv.abs (ce.comp mono.tendsto_atTop) fun i => hl (φ i)⟩

end
end Tame.Ray.Box.ScaleArray

end
