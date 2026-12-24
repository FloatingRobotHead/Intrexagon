module

public import Intrexagon.PartialOrderMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def safeBelow (f : ℝ → Strip) (P Q : Set ℝ) (j dir : ℝ) :=
  ∀ i ∈ closure P, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ tests f P Q → dir * ((f w.1).2.2 - (f w.2).2.2) ≤ 0

abbrev LowPartial (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q S : Set ℝ)
    (F : Set Strip) (δ : ℝ) := Partial M f I P Q S F δ true

variable {f : ℝ → Strip} {I P Q S : Set ℝ} {F : Set Strip} {δ i j dir : ℝ}

theorem Pieces.below (h : Pieces f I P Q) (sep : j ∉ closure P)
    (ok : safeBelow f P Q j dir) : safeSign f (reversedTests f P Q) j dir := by
  intro i m e
  have hit : (i,j) ∈ closure (tests f P Q) :=
    (MapsTo.closure (f := Prod.swap) (s := reversedTests f P Q) (t := tests f P Q)
      (fun _ v => v) continuous_swap) m
  obtain ⟨p,_,z⟩ := h.test_limit hit
  have ne : (f j).1 ≠ (f i).1 := by
    intro a
    have b := h.review.bounds hit
    have ij : i = j := h.inj b.1 b.2 (Prod.ext a.symm e.symm)
    exact sep (ij ▸ p)
  exact (continuous_swap.tendsto (j,i)).eventually (ok i p (z.lt_of_ne ne) e.symm)

theorem _root_.Tame.Level.no_lower (k : ℝ → Strip) (I : Set ℝ) : LowerBy k k I :=
  ⟨fun _ => 0,continuous_const,fun i _ => by simp⟩

theorem Pieces.low_motion (h : Pieces f I P Q) (cf : IsClosed F) (p : 0 < δ)
    (sub : S ⊆ I) (out : ∀ j ∈ S, j ∉ closure P ∧ f j ∉ F)
    (group : groupSigns f (reversedTests f P Q) S) :
    ∃ M, LowPartial M f I P Q S F δ := by
  obtain ⟨M,m,_⟩ := h.strong_motion true (Level.no_lower f I) cf p sub out group
  exact ⟨M,m⟩

theorem Pieces.mapped (v : Pieces f I P Q) (M : Strip ≃ₜ Strip) : Pieces (M ∘ f) I P Q :=
  ⟨v.comp,M.continuous.comp_continuousOn v.cont,fun _ a _ b e => v.inj a b (M.injective e),
    v.first,v.last⟩

theorem Pieces.lower {k : ℝ → Strip} (v : Pieces k I P Q) (s : LowerBy k f I) :
    Pieces f I P Q := by
  obtain ⟨G,_,e,_⟩ := s.chart
  have h := v.mapped G
  exact ⟨v.comp,h.cont.congr e.symm,fun _ a _ b d =>
    h.inj a b ((e a).trans (d.trans (e b).symm)),v.first,v.last⟩

end
end Tame.Flow

end
