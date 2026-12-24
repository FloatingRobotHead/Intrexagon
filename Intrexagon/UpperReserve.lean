module

public import Intrexagon.RemoteCaps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I Q D B W V : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

open Engulf
variable {U T : Set Z}

structure UpperReserve (f : ℝ → Strip) (I Q B : Set ℝ) (u : Z) (z : ℝ) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  core : ∀ i ∈ visits f I u, (f i).1 < z →
    ∀ᶠ s in 𝓝[I] i, s ∈ Q → (f s).2 ∈ closure U
  edge : ∀ i ∈ visits f I u, i ∈ B →
    z < (f i).1 ∧ ∀ᶠ s in 𝓝[I] i, (f s).2 ∉ U ∧ ((f s).2 ∈ closure U → (f s).2 ∈ T)

def CanLiftOff (f : ℝ → Strip) (I Q B : Set ℝ) (u : Z) (z : ℝ) :=
  IsClosed B ∧ ∃ U T, UpperReserve f I Q B u z U T

theorem JointData.lift_off (h : JointData J K p L l t r R b f)
    (a : CanLiftOff f (Icc L R) (wings L l r R) B (f b).2 z)
    (hi : (f b).1 < z) (gap : GapAt f (Icc L R) (f b).2 z)
    : ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B := by
  obtain ⟨cb,U,T,q⟩ := a
  have k := h.frame
  let W := {i | z < (f i).1}
  have stable : StableRank f (Icc L R) W (f b).2 :=
    stable_above k.cont.fst (fun _ m => gap _ m.1 m.2)
  have un := h.joint.uniform k h.weak W hi.not_gt stable
  have small := h.weak.small
  rw [← adverse_bad k.pieces] at small
  intro M F D e kept
  exact reserve_one (B := B) un k.whole k.cont k.inj small q.side q.sparse cb h.joint.mem hi.not_gt
    W Subset.rfl (by
      intro x m bx
      obtain ⟨y,hx⟩ := q.edge x m bx
      exact ((k.cont.fst x m.1).eventually (lt_mem_nhds y)).and hx) (by
      intro x m
      rcases (gap x m.1 m.2).lt_or_gt with y|y
      · right; left
        filter_upwards [(k.cont.fst x m.1).eventually (gt_mem_nhds y),q.core x m y]
          with _ ky g _ h t
        rcases t with t|t
        · exact (ky.not_gt (lt_trans h t.2.2)).elim
        exact g t.1
      exact .inl ((k.cont.fst x m.1).eventually (lt_mem_nhds y))) e kept

end
end Tame.Level

end
