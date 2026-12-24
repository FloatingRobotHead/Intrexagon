module

public import Intrexagon.SpatialEject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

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
