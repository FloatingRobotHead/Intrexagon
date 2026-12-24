module

public import Intrexagon.SafeSteps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def tests (k : ℝ → Strip) (P Q : Set ℝ) : Set Times :=
  {w | w.1 ∈ P ∧ w.2 ∈ Q ∧ (k w.2).1 < (k w.1).1 ∧ (k w.1).2.1 = (k w.2).2.1}

def conflicts (k : ℝ → Strip) (P Q : Set ℝ) : Set ℝ :=
  {i | i ∈ P ∧ ∃ j ∈ Q, (k j).1 < (k i).1 ∧ (k i).2 = (k j).2}

def safeAgainst (k : ℝ → Strip) (P Q : Set ℝ) (i dir : ℝ) :=
  ∀ j ∈ closure Q, (k j).1 < (k i).1 → (k i).2 = (k j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ tests k P Q → dir * ((k w.2).2.2 - (k w.1).2.2) ≤ 0

def clearable (k : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ T ⊆ conflicts k P Q, IsPreconnected T →
    (∀ i ∈ T, safeAgainst k P Q i 1) ∨ (∀ i ∈ T, safeAgainst k P Q i (-1))

structure Pieces (k : ℝ → Strip) (I P Q : Set ℝ) : Prop where
  comp : IsCompact I
  cont : ContinuousOn k I
  inj : InjOn k I
  first : P ⊆ I
  last : Q ⊆ I

variable {k f : ℝ → Strip} {I P Q : Set ℝ} {i j dir δ : ℝ} {F : Set Strip}

theorem Pieces.review (h : Pieces k I P Q) : Review k I (tests k P Q) :=
  ⟨h.comp,h.cont,h.inj,fun _ a => ⟨h.first a.1,h.last a.2.1⟩,fun _ a => a.2.2.2⟩

theorem Pieces.test_limit (h : Pieces k I P Q) (m : (i,j) ∈ closure (tests k P Q)) :
    i ∈ closure P ∧ j ∈ closure Q ∧ (k j).1 ≤ (k i).1 := by
  have sub : closure (tests k P Q) ⊆ closure P ×ˢ closure Q :=
    closure_minimal (fun _ b => ⟨subset_closure b.1,subset_closure b.2.1⟩)
      (isClosed_closure.prod isClosed_closure)
  have c := (h.cont.prodMap h.cont).mono h.review.bounds
  have a : Tendsto (Prod.map k k) (𝓝[closure (tests k P Q)] (i,j))
      (𝓝 (k i,k j)) := c _ m
  have often : ∃ᶠ w in 𝓝[closure (tests k P Q)] (i,j), w ∈ tests k P Q :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp m).mono
      fun _ v => ⟨v,subset_closure v⟩)
  exact ⟨(sub m).1,(sub m).2,le_of_tendsto_of_tendsto_of_frequently
    a.snd_nhds.fst_nhds a.fst_nhds.fst_nhds (often.mono fun _ b => b.2.2.1.le)⟩

theorem Pieces.safe (h : Pieces k I P Q) (sep : i ∉ closure Q)
    (ok : safeAgainst k P Q i dir) : safeSign k (tests k P Q) i dir := by
  intro j m e
  obtain ⟨_,q,z⟩ := h.test_limit m
  have ne : (k j).1 ≠ (k i).1 := by
    intro a
    have b := h.review.bounds m
    have ij : j = i := h.inj b.2 b.1 (Prod.ext a e.symm)
    exact sep (ij ▸ q)
  exact ok j q (z.lt_of_ne ne) e

theorem Pieces.signs (h : Pieces k I P Q)
    (out : ∀ i ∈ conflicts k P Q, i ∉ closure Q) (can : clearable k P Q) :
    groupSigns k (tests k P Q) (conflicts k P Q) :=
  fun T sub c => (can T sub c).imp (fun a i m => h.safe (out _ (sub m)) (a _ m))
    (fun b i m => h.safe (out _ (sub m)) (b _ m))

end
end Tame.Flow

end
