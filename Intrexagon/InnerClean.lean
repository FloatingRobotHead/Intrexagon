module

public import Intrexagon.OuterClean
public import Intrexagon.LateSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a i j x y z L l r R : ℝ} {f g : ℝ → Strip} {I : Set ℝ}
  {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

def ceiling (u : Z) (δ a : ℝ) := wall u δ ∪ {x : Strip | a ≤ x.1}

structure InnerClean (g : ℝ → Strip) (L l r R z : ℝ) : Prop where
  frame : PairFrame g L l r R
  joint : SingleJoint g L l r R r
  high : z < (g r).1
  low : ∀ j ∈ Ioo l r, (g j).2 = (g r).2 → (g j).1 < z
  clear : ∀ᶠ v in 𝓝 (g r).2, v ∈ ErrorFootprint g (Ioo l r) (wings L l r R) → v = (g r).2

theorem PreparedPair.clean_inner (h : PreparedPair J K p L l t r R f) (n : ordinate J K p r ≠ 0)
    (e : LastVisits J K p L l t r R) (base : ∀ i ∈ Icc L R, (f i).1 < a) (pos : 0 < δ) :
    ∃ M z, Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (ceiling (f r).2 δ a) (f r).2 M ∧ M (f r) = f r ∧ InnerClean (M ∘ f) L l r R z := by
  obtain ⟨z,p,d⟩ := h.last_zone n e
  obtain ⟨_,s⟩ := e.short
  have k := h.jointData (s.distinct_ordinary (.inr n)) (.inr rfl) n
  obtain ⟨M,x,same,only,out,clear⟩ := k.clear_joint d
    (isClosed_Ici (a := a)) (fun i m => (base i m).not_ge) pos
  refine ⟨M,z,x,same,h.frame.moved x.thin,only,?_,?_,?_⟩
  · rwa [Function.comp_apply,same]
  · intro i mi y
    simp only [Function.comp_apply,same] at y
    rw [Function.comp_apply,x.height]
    exact lt_of_not_ge fun l => out i (h.frame.pieces.first mi) y ⟨mi,l⟩
  simpa only [Function.comp_apply,same] using clear

end
end Tame.Level

end
