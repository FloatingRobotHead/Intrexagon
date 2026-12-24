module

public import Intrexagon.BlockOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def Earlier (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  BlockLE (ordinate J K p) m

def TurnsIn (J : Camera) (K : Knot) (p : ℝ) (s : Bool) (b d : ℝ) : Prop :=
  let g := orients s (level J K p (ordinate J K p b))
  Initial g b d ∧ Minus g b

structure Retreat (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d a c : ℝ) : Prop where
  cd : c < d
  same : Earlier J K p m d c
  strict : ¬ Earlier J K p m b a
  side : ∃ s, TurnsIn J K p s b d

structure Outward (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d a c : ℝ) : Prop where
  first : a ≤ b
  last : d ≤ c ∨ Retreat J K p m b d a c

structure BPair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (i j : ℝ) : Prop where
  lt : i < j
  active : StraddleB J K p m i j

def FPair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (i j : ℝ) :=
  BPair J K.back (-p) m (backwards j) (backwards i)

variable {J : Camera} {K : Knot} {p a b c d i j : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem Earlier.trans (h : Earlier J K p m a b) (u : Earlier J K p m b c) :
    Earlier J K p m a c := BlockLE.trans h u

theorem Earlier.back (h : Earlier J K p m a b) :
    Earlier J K.back (-p) m (backwards b) (backwards a) := by
  rcases le_or_gt a b with ab|ba
  · exact Or.inl (sub_le_sub_left ab _)
  have eq : ordinate J K.back (-p) (backwards b) = ordinate J K p a := by
    simpa only [ordinate,proj,alt,back_ray] using (BlockLE.link h ba.le)
  right
  rw [eq]
  obtain ⟨s,l⟩ := BlockLE.const h ba
  refine ⟨s,?_⟩
  intro x mx
  rw [ordinate,reverse_proj]
  exact l _ (reverse_icc mx)

theorem Earlier.unback (h : Earlier J K.back (-p) m (backwards b) (backwards a)) :
    Earlier J K p m a b := by
  simpa only [back_twice,neg_neg,back_back] using h.back

theorem Outward.more (h : Outward J K p m b d a c) : Earlier J K p m d c :=
  h.last.elim (fun u => Or.inl u) Retreat.same

theorem Outward.other (h : Outward J K.back (-p) m (backwards c) (backwards a)
    (backwards j) (backwards i)) : Earlier J K p m i a ∧ c ≤ j :=
  ⟨h.more.unback,back_order.le_iff_ge.mp h.first⟩

theorem orients_zero (s : Bool) (g : ℝ → ℝ) (u : ℝ) : orients s g u = 0 ↔ g u = 0 := by
  cases s <;> simp [orients]

theorem Active.gap (h : Active g b d) : NonflatGap g b d := by
  rcases h with h|h
  · exact h.1.1
  simpa [NonflatGap] using (show NonflatGap (-g) b d from h.1.1)

theorem BPair.separate (h : BPair J K p m b d)
    (live : ∀ i ∈ Icc b d, front J K p i) :
    ∃ x y, x < y ∧ (∀ i, Earlier J K p m i b → i ≤ x) ∧
      (∀ j, Earlier J K p m d j → y ≤ j) := by
  have ct : ContinuousOn (ordinate J K p) (Icc b d) :=
    fun i m => ((live i m).near tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)).2.2.snd_nhds
  apply BlockLE.barrier h.active.bond.on.symm h.lt ct
  intro s
  obtain ⟨u,m,nz⟩ := (h.active.act rfl s).gap
  exact ⟨u,m,fun e => nz ((live u (Ioo_subset_Icc_self m)).level_iff.mpr e)⟩

theorem FPair.lt (h : FPair J K p m a c) : a < c := by simpa [backwards] using BPair.lt h

theorem FPair.active (h : FPair J K p m a c) : StraddleF J K p m a c :=
  BPair.active h

theorem BPair.reverse (h : BPair J K p m a c) :
    FPair J K.back (-p) m (backwards c) (backwards a) := by
  simpa only [FPair,back_twice,neg_neg,back_back] using h

end
end Tame.Level

end
