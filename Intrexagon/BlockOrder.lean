module

public import Intrexagon.LayerChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def BlockLE (f : ℝ → ℝ) (m : Mode) (a b : ℝ) : Prop :=
  a ≤ b ∨ (Signed m (f a) ∧ ∀ i ∈ Icc b a, f i = f a)

variable {a b c i j x y : ℝ} {m : Mode} {f : ℝ → ℝ}

theorem BlockLE.const (h : BlockLE f m a b) (ba : b < a) :
    Signed m (f a) ∧ ∀ i ∈ Icc b a, f i = f a :=
  h.resolve_left ba.not_ge

theorem BlockLE.link (h : BlockLE f m a b) (ba : b ≤ a) : f b = f a := by
  rcases h with u|w
  · rw [u.antisymm ba]
  exact w.2 b ⟨le_rfl,ba⟩

theorem BlockLE.trans (u : BlockLE f m a b) (v : BlockLE f m b c) : BlockLE f m a c := by
  rcases le_or_gt a c with ac|ca
  · exact Or.inl ac
  right
  rcases le_or_gt a b with ab|ba
  · obtain ⟨s,h⟩ := v.const (ca.trans_le ab)
    have eq := h a ⟨ca.le,ab⟩
    rw [eq]
    exact ⟨s,fun _ n => h _ (Icc_subset_Icc_right ab n)⟩
  obtain ⟨s,h⟩ := u.const ba
  refine ⟨s,?_⟩
  intro x q
  rcases le_or_gt b x with bx|xb
  · exact h x ⟨bx,q.2⟩
  exact ((v.const (q.1.trans_lt xb)).2 x ⟨q.1,xb.le⟩).trans (u.link ba.le)

theorem BlockLE.barrier (e : f a = f b) (ab : a < b) (ct : ContinuousOn f (Icc a b))
    (gap : Signed m (f a) → ∃ u ∈ Ioo a b, f u ≠ f a) :
    ∃ x y, x < y ∧ (∀ i, BlockLE f m i a → i ≤ x) ∧
      (∀ j, BlockLE f m b j → y ≤ j) := by
  by_cases h : Signed m (f a)
  · obtain ⟨u,⟨au,ub⟩,ne⟩ := gap h
    have near := (ct u ⟨au.le,ub.le⟩).continuousAt (Icc_mem_nhds au ub)
    have ev := near.eventually_ne ne
    obtain ⟨x,⟨ax,xu⟩,nx⟩ := ((show ∀ᶠ x in 𝓝[<] u, x ∈ Ioo a u from Ioo_mem_nhdsLT au).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨x,u,xu,?_,?_⟩
    · intro i v
      by_contra! xi
      have bad := (v.const (ax.trans xi)).2 x ⟨ax.le,xi.le⟩
      exact nx (bad.trans (v.link (ax.trans xi).le).symm)
    exact fun j v => not_lt.mp fun z =>
      ne (((v.const (z.trans ub)).2 u ⟨z.le,ub.le⟩).trans e.symm)
  refine ⟨a,b,ab,?_,?_⟩
  · exact fun i v => not_lt.mp fun z => h ((v.link z.le) ▸ (v.const z).1)
  intro j v
  exact not_lt.mp fun z => h (by rw [e]; exact (v.const z).1)
end
end Tame.Level

end
