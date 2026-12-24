module

public import Intrexagon.FullRules

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Horizontal Set Filter Topology
noncomputable section

def listed (g : ℝ → ℝ) := {i | (∃ᶠ u in 𝓝 i, g u ≠ 0) ∧
  ((∃ r > i, ∀ u ∈ Icc i r, g u = 0) ∨ (∃ r < i, ∀ u ∈ Icc r i, g u = 0))}

def extended (g : ℝ → ℝ) := family g ∪ (fun i => {i}) '' listed g

variable {g : ℝ → ℝ} {i j k r s p x a : ℝ} {J : Camera} {K : Knot} {V : Set ℝ}

theorem End.list (h : End g i) : i ∈ listed g :=
  ⟨h.1.mono (fun _ v => v.ne'),h.2.2⟩

private theorem outside (h : ∃ᶠ u in 𝓝 j, g u ≠ 0)
    (eq : ∀ u ∈ Icc i k, g u = 0) (ij : i < j) (jk : j < k) : False := by
  obtain ⟨u,hu,ne⟩ := frequently_iff.mp h (Icc_mem_nhds ij jk)
  exact ne (eq u hu)

theorem listed_countable (g : ℝ → ℝ) : (listed g).Countable := by
  let A (q : ℚ) := {i : ℝ | (∃ᶠ u in 𝓝 i, g u ≠ 0) ∧ i < q ∧ ∀ u ∈ Icc i (q:ℝ), g u = 0}
  let B (q : ℚ) := {i : ℝ | (∃ᶠ u in 𝓝 i, g u ≠ 0) ∧ (q:ℝ) < i ∧ ∀ u ∈ Icc (q:ℝ) i, g u = 0}
  have a (q : ℚ) : (A q).Subsingleton := by
    rintro i ⟨di,hi,ei⟩ j ⟨dj,hj,ej⟩
    exact le_antisymm (le_of_not_gt fun ji => outside di ej ji hi)
      (le_of_not_gt fun ij => outside dj ei ij hj)
  have b (q : ℚ) : (B q).Subsingleton := by
    rintro i ⟨di,hi,ei⟩ j ⟨dj,hj,ej⟩
    exact le_antisymm (le_of_not_gt fun ji => outside dj ei hj ji)
      (le_of_not_gt fun ij => outside di ej hi ij)
  have ct : ((⋃ q, A q) ∪ (⋃ q, B q)).Countable :=
    (countable_iUnion fun q => (a q).countable).union (countable_iUnion fun q => (b q).countable)
  apply ct.mono
  rintro i ⟨di,⟨j,ij,h⟩|⟨j,ji,h⟩⟩
  · obtain ⟨q,iq,qj⟩ := exists_rat_btwn ij
    exact Or.inl (mem_iUnion.mpr ⟨q,di,iq,fun u m => h u ⟨m.1,m.2.trans qj.le⟩⟩)
  · obtain ⟨q,jq,qi⟩ := exists_rat_btwn ji
    exact Or.inr (mem_iUnion.mpr ⟨q,di,qi,fun u m => h u ⟨jq.le.trans m.1,m.2⟩⟩)

theorem pinned (h : AtPlane J K p i x a) (li : i ∈ listed (signal J K p)) :
    Mark J K p (extended (signal J K p)) {i} i x a := by
  refine ⟨h,mem_singleton _,?_,{i},Or.inr ⟨i,li,rfl⟩,Eventually.of_forall fun _ => Iff.rfl⟩
  rintro u (rfl : u = i)
  exact h.level

theorem localized (h : AtPlane J K p i x a) (v : V ∈ 𝓝 i) :
    Mark J K p (extended (signal J K p)) (keep (signal J K p) i ∩ V) i x a := by
  obtain ⟨o,m,f,R,u,e⟩ := mark_near h v
  exact ⟨o,m,f,R,Or.inl u,e⟩

theorem pinned_fixed (h : AtPlane J K p i x a) (s r : ℝ) :
    ¬ Movable (sites (reframe J s r) K p {i}) (change x s r,a) := by
  intro mv
  obtain ⟨y,⟨v,(rfl : v = i),e⟩,lt⟩ := mv.1.exists
  have f := reframed h s r
  have ht : y.2 = a := mul_right_cancel₀ (positive f).ne' (e.denom.trans f.denom.symm)
  have eq := e.horiz
  rw [ht,f.horiz] at eq
  exact lt.ne eq.symm

end
end Tame.Support

end
