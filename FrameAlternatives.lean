module

public import FullCover
public import RearPlanePieces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

def CollinearFrame (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :=
  ∀ j, vertices K w x j ∈ through K (wz K hw hs x)

def Selected (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  GoodRear K hw hs x ∧ (CompletedForward K hw hs x → FlatFrame K w x) ∧
    (¬ CollinearFrame K hw hs x → ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
      ∃ P ∈ withGrid K (Support.planes K), vertices K w x k ∈ K.activeImage P)

theorem selection_pieces (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (no : ¬ OpenPairs K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ RearCuttable K hw hs A) ∧
      ∀ x : FrameBase τ, GoodRear K hw hs x →
        (∀ i ∈ C, x ∉ i) → Selected K hw hs x := by
  obtain ⟨C,cc,hc,cov⟩ := all_collinear_pieces (τ := τ) K hw hs no
  obtain ⟨D,cd,hd,thin⟩ := rear_sparse_pieces (τ := τ) K hw hs _
    (Support.countable_planes K) (fun _ => listed_closed)
  refine ⟨C ∪ D,cc.union cd,fun A h => h.elim (hc A) (hd A),?_⟩
  intro x g avoid
  refine ⟨g,?_,fun off => thin x off (fun i hi => avoid i (Or.inr hi))⟩
  · intro comp
    by_contra flat
    have on := comp.on_line
    have free : ∀ a b : ℝ, a < b → ∃ u ∈ Icc a b, K.curve u ∉ through K (wz K hw hs x) := by
      intro a b ab
      by_contra! bad
      exact g on (rational_of_arc K _ ab bad)
    obtain ⟨i,hi,xi⟩ := mem_sUnion.mp (cov x comp
      (fun j => active_of_thin K (axisLine_closed _ _) free (vertices_mem K w x j) (on j)) flat)
    exact avoid i (Or.inl hi) xi

variable {a b : Time} {p u v : ℝ} {X Y : Point}

theorem fitted_plane (fit : Fit K (orderedTimes hw hs x a b) p u v X Y)
    (no : ¬ Minor.HasCertificate K) (cf : ¬ CollinearFrame K hw hs x) :
    ∃ P ∈ Support.planes K, ∀ i, K.curve (orderedTimes hw hs x a b i) ∈ P := by
  apply (fit.alternative.resolve_left no).resolve_left
  intro line
  apply cf
  intro j
  rw [ordered_rearLine K hw hs x a b,common_line fit.order fit.width line,
    ← six_frame K hw hs x a b j]
  exact line _

theorem all_on_frame_line (fit : Fit K (orderedTimes hw hs x a b) p u v X Y)
    (line : CollinearFrame K hw hs x) :
    ∀ i, K.curve (orderedTimes hw hs x a b i) ∈ through K (wz K hw hs x) := by
  let P := K.curve ∘ orderedTimes hw hs x a b
  intro i
  change P i ∈ _
  rw [← frame_image P fit.red fit.blue i]
  exact frameMap_mem _ _ _ _ _ (Submodule.span ℝ {(wz K hw hs x).2.val}) _ _
    (line 0) (line 1) (line 2) (line 3)

end
end Tame.Ray.Box

end
