module

public import Intrexagon.Reserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

variable {f : ℝ → Strip} {F : Set Strip} {T : Set Z} {s t δ : ℝ} {u : Z} {x : Strip}
  {M : Strip ≃ₜ Strip}
variable {P Q V W B : Set ℝ} {b e : ℝ}

theorem split_stable (h : SplitAt s b t P Q) {i} (k : i ∈ Icc s t) (n : i ≠ b) :
    ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ P ↔ i ∈ P) ∧ (x ∈ Q ↔ i ∈ Q) := by
  suffices ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ Ico s b ↔ i ∈ Ico s b) ∧ (x ∈ Ioc b t ↔ i ∈ Ioc b t) by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact this
    exact this.mono fun _ m => m.symm
  rcases n.lt_or_gt with l|l
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)]
      with x a p using ⟨iff_of_true ⟨a.1,p⟩ ⟨k.1,l⟩,iff_of_false (fun h => p.not_gt h.1)
        (fun h => l.not_gt h.1)⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds l)]
    with x a p using ⟨iff_of_false (fun h => p.not_gt h.2) (fun h => l.not_gt h.2),
      iff_of_true ⟨p,a.2⟩ ⟨l,k.2⟩⟩

theorem away_adverse (k : Pieces f (Icc s t) P Q) (d : Disjoint P Q)
    (g : WeakErrors f (Icc s t) P Q)
    (stable : ∀ i ∈ visits f (Icc s t) u, i ≠ b →
      ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ P ↔ i ∈ P) ∧ (x ∈ Q ↔ i ∈ Q)) :
    AwayUniform f (Icc s t) (adverse f P Q) b u := by
  intro W m w
  have z (i) (e : i ∈ visits f (Icc s t) u) :
      ∀ᶠ x in 𝓝[Icc s t] i, (x ∈ P ∩ W ↔ i ∈ P ∩ W) ∧ (x ∈ Q ∩ W ↔ i ∈ Q ∩ W) := by
    by_cases l : i ∈ W
    · filter_upwards [stable i e (fun eq => m (eq ▸ l)),w i e] with x r y using
        ⟨and_congr r.1 y,and_congr r.2 y⟩
    filter_upwards [w i e] with x y
    exact ⟨iff_of_false (fun u => l (y.mp u.2)) (fun u => l u.2),
      iff_of_false (fun u => l (y.mp u.2)) (fun u => l u.2)⟩
  have e : withinBands (adverse f P Q) W = adverse f (P ∩ W) (Q ∩ W) := by
    ext x y
    simp only [withinBands,adverse,mem_inter_iff]
    tauto
  rw [e]
  have j : Pieces f (Icc s t) (P ∩ W) (Q ∩ W) :=
    ⟨k.comp,k.cont,k.inj,fun _ a => k.first a.1,fun _ a => k.last a.1⟩
  exact weak_uniform j (d.mono inter_subset_left inter_subset_left)
    (fun i a => (z i a).mono fun _ v => v.1) (fun i a => (z i a).mono fun _ v => v.2)
    (fun _ a _ b => g.cones _ a.1 _ b.1)

end
end Tame.Clear

end
