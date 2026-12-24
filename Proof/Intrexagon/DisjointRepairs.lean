module

public import Intrexagon.CutDisk
public import Intrexagon.SeparateTip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}
  {M : Strip ≃ₜ Strip}
variable {a d ρ : ℝ} {N : Strip ≃ₜ Strip}

theorem Site.fix (h : Site f A b C P Q F) (o : WholeBefore f P Q) :
    LocalMotion f b P Q F :=
  local_reduce (assemble (one_band (cylinder separate))) h o

structure DiskOrder (f : ℝ → Strip) (P Q : Set ℝ) (u : Z) (ρ : ℝ)
    (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  small : Stack.Small M ρ
  stop : ∀ x : Strip, ρ ≤ dist x.2 u → M x = x
  order : WholeBefore (M ∘ f) (trim f P u ρ) (trim f Q u ρ)

theorem Junction.shrink (h : Junction f A C P Q b d)
    (p : 0 < ρ) (s : ρ < dist (f d).2 (f b).2) :
    ∃ M, DiskOrder f P Q (f b).2 ρ M := by
  obtain ⟨U,V,y,e,a,c⟩ := h.restrict p s
  obtain ⟨M,m,q,_,w,k⟩ := y.fix e ρ p
  rw [a,c] at k
  exact ⟨M,m,q,w,k⟩

theorem DiskOrder.stays (h : DiskOrder f P Q u ρ M) (x : Strip) :
    dist (M x).2 u < ρ ↔ dist x.2 u < ρ := by
  constructor
  · intro a
    by_contra! n
    rw [h.stop x n] at a
    exact n.not_gt a
  intro a
  by_contra! n
  have e := M.injective (h.stop _ n)
  rw [e] at n
  exact n.not_gt a

theorem both_disks {v : Z} (l : ρ+ρ ≤ dist u v)
    (m : DiskOrder f P Q u ρ M) (n : DiskOrder f P Q v ρ N)
    (o : ∀ i ∈ P, ∀ j ∈ Q, (f i).2 = (f j).2 →
      ρ ≤ dist (f i).2 u → ρ ≤ dist (f i).2 v → (f i).1 ≤ (f j).1) :
    WholeBefore (M.trans N ∘ f) P Q := by
  have sep (z : Z) (h : dist z u < ρ) : ρ ≤ dist z v :=
    le_of_not_gt fun g => (l.trans (dist_triangle_left _ _ z)).not_gt (add_lt_add h g)
  intro i mi j mj eq
  change (N (M (f i))).2 = (N (M (f j))).2 at eq
  change (N (M (f i))).1 ≤ (N (M (f j))).1
  by_cases a : dist (N (M (f i))).2 v < ρ
  · have r (x : Strip) (h : dist (N (M x)).2 v < ρ) :
        M x = x ∧ dist x.2 v < ρ := by
      have g := (n.stays _).mp h
      have e := m.stop x (le_of_not_gt fun a => g.not_ge (sep _ ((m.stays _).mpr a)))
      exact ⟨e,e ▸ g⟩
    obtain ⟨x,xi⟩ := r _ a
    obtain ⟨y,yj⟩ := r (f j) (eq ▸ a)
    rw [x,y] at eq ⊢
    exact n.order _ ⟨mi,xi.le⟩ _ ⟨mj,yj.le⟩ eq
  have far := le_of_not_gt a
  have far' : ρ ≤ dist (N (M (f j))).2 v := eq ▸ far
  rw [N.injective (n.stop _ far),N.injective (n.stop _ far')] at eq ⊢
  rcases lt_or_ge (dist (M (f i)).2 u) ρ with y|y
  · have w : dist (M (f j)).2 u < ρ := eq ▸ y
    exact m.order i ⟨mi,((m.stays _).mp y).le⟩ j ⟨mj,((m.stays _).mp w).le⟩ eq
  have z : ρ ≤ dist (M (f j)).2 u := eq ▸ y
  rw [N.injective (n.stop _ far)] at far
  rw [M.injective (m.stop _ y),M.injective (m.stop _ z)] at eq ⊢
  exact o i mi j mj eq (M.injective (m.stop _ y) ▸ y) (M.injective (m.stop _ y) ▸ far)

def CloseRanks (f : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ WholeBefore (M ∘ f) P Q

theorem Junction.repair (h : Junction f A C P Q b d) (k : Junction f A C P Q d b)
    (s : (f b).2 ≠ (f d).2) : CloseRanks f P Q := by
  intro δ pos
  let ρ := min (δ/2) (dist (f b).2 (f d).2 / 2)
  have p : 0 < ρ := lt_min (half_pos pos) (half_pos (dist_pos.mpr s))
  have r : ρ ≤ δ/2 := min_le_left _ _
  have l : ρ+ρ ≤ dist (f b).2 (f d).2 := by
    have g : ρ ≤ dist (f b).2 (f d).2 / 2 := min_le_right _ _
    linarith
  have t : ρ < dist (f b).2 (f d).2 := (lt_add_of_pos_left _ p).trans_le l
  obtain ⟨M,m⟩ := h.shrink p (by rwa [dist_comm])
  obtain ⟨N,n⟩ := k.shrink p t
  refine ⟨M.trans N,m.approx.trans n.approx,
    small_pair (fun x => (m.small x).trans_le r) (fun x => (n.small x).trans_le r),
    both_disks l m n ?_⟩
  intro i mi j mj eq y z
  have a : (f i).2 ≠ (f b).2 := dist_pos.mp (p.trans_le y)
  have b' : (f i).2 ≠ (f d).2 := dist_pos.mp (p.trans_le z)
  exact h.ord i ⟨mi,fun e => a (by rw [e]),fun e => b' (by rw [e])⟩ j
    ⟨mj,fun e => a (by rw [eq,e]),fun e => b' (by rw [eq,e])⟩ eq

end
end Tame.Tip

end
