module

public import Intrexagon.AdversePairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord Flow Turn Stack
noncomputable section

def chosenSign (J : Camera) (K : Knot) (p k : ℝ) (T Q : Set ℝ) :=
  (∀ i ∈ T, ∀ j ∈ closure Q, Bond J K p j i → ¬ Far (level J K p k) j i) ∨
  (∀ i ∈ T, ∀ j ∈ closure Q, Bond J K p j i → ¬ Far (-level J K p k) j i)

def byLevel (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ T ⊆ conflicts (Chord.image J K p) P Q, IsPreconnected T →
    ∀ k, (∀ i ∈ T, ordinate J K p i = k) → chosenSign J K p k T Q

def orients (s : Bool) (g : ℝ → ℝ) : ℝ → ℝ := if s then g else -g

def weight (s : Bool) : ℝ := if s then 1 else -1

variable {J : Camera} {K : Knot} {p k i j : ℝ} {P Q T : Set ℝ}

theorem oriented_bound (hi : front J K p i) (hj : front J K p j) (k : ℝ) (s : Bool) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), 0 ≤ orients s (level J K p k) w.1 →
      orients s (level J K p k) w.2 ≤ 0 →
      weight s * (ordinate J K p w.2 - ordinate J K p w.1) ≤ 0 ∧
      (ordinate J K p w.1 = ordinate J K p w.2 → ordinate J K p w.1 = k) := by
  filter_upwards [(near_ordinate (k := k) hi).prod_nhds (near_ordinate (k := k) hj)]
    with w h a z
  cases s with
  | true =>
    have u : k ≤ ordinate J K p w.1 := not_lt.mp (fun n => a.not_gt (h.1.2.mpr n))
    have v : ordinate J K p w.2 ≤ k := not_lt.mp (fun n => z.not_gt (h.2.1.mpr n))
    simp only [weight,↓reduceIte,one_mul]
    exact ⟨sub_nonpos.mpr (v.trans u),fun e => (e.trans_le v).antisymm u⟩
  | false =>
    simp [orients] at a z
    have u : ordinate J K p w.1 ≤ k := not_lt.mp (fun n => a.not_gt (h.1.1.mpr n))
    have v : k ≤ ordinate J K p w.2 := not_lt.mp (fun n => z.not_gt (h.2.2.mpr n))
    simp only [weight,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_sub]
    exact ⟨sub_nonpos.mpr (u.trans v),fun e => u.antisymm (v.trans_eq e.symm)⟩

theorem Bond.missing_bound {s : Bool} (o : Bond J K p j i)
    (h : ¬ Far (orients s (level J K p k)) j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), weight s * (ordinate J K p w.2 - ordinate J K p w.1) ≤ 0 ∧
      (ordinate J K p w.1 = ordinate J K p w.2 → ordinate J K p w.1 = k) := by
  obtain ⟨lo,hi⟩ := not_or.mp h
  filter_upwards [(not_frequently.mp hi).prod_nhds (not_frequently.mp lo),
    oriented_bound o.high o.low k s] with w a use
  exact use (not_lt.mp a.1) (not_lt.mp a.2)

theorem chosenSign.safe (s : chosenSign J K p k T Q)
    (a : ∀ i ∈ T, front J K p i) (b : ∀ j ∈ closure Q, front J K p j) :
    (∀ i ∈ T, safeAgainst (Chord.image J K p) P Q i 1) ∨
    (∀ i ∈ T, safeAgainst (Chord.image J K p) P Q i (-1)) := by
  have safe (w : Bool) (h : ∀ i ∈ T, ∀ j ∈ closure Q, Bond J K p j i →
      ¬ Far (orients w (level J K p k)) j i) :
      ∀ i ∈ T, safeAgainst (Chord.image J K p) P Q i (weight w) := by
    intro i mi j mj z e
    have o : Bond J K p j i := ⟨b j mj,a i mi,e.symm,z⟩
    exact (o.missing_bound (h i mi j mj o)).mono fun _ v _ => v.1
  exact s.imp (safe true) (safe false)

theorem byLevel.extreme (s : byLevel J K p P Q)
    (a : ∀ i ∈ P, front J K p i) (b : ∀ j ∈ Q, front J K p j)
    (m : i ∈ conflicts (Chord.image J K p) P Q) :
    ordinate J K p i ∈ extrema (ordinate J K p) := by
  have choice := s {i} (singleton_subset_iff.mpr m) isPreconnected_singleton
    (ordinate J K p i) (by simp)
  obtain ⟨mi,j,mj,z,e⟩ := m
  have o : Bond J K p j i := ⟨b j mj,a i mi,e.symm,z⟩
  rcases choice with y|y
  · exact Or.inr ⟨i,rfl,((miss_up o.low o.high).mp (y i rfl j (subset_closure mj) o)).2⟩
  exact Or.inl ⟨i,rfl,((miss_down o.low o.high).mp (y i rfl j (subset_closure mj) o)).2⟩

theorem byLevel.constant (s : byLevel J K p P Q)
    (a : ∀ i ∈ P, front J K p i) (b : ∀ j ∈ Q, front J K p j)
    (sub : T ⊆ conflicts (Chord.image J K p) P Q) (c : IsPreconnected T) :
    ∃ k, ∀ i ∈ T, ordinate J K p i = k := by
  have hi (i) (m : i ∈ T) := a _ (sub m).1
  have ct : ContinuousOn (ordinate J K p) T :=
    fun i m => ((hi i m).near tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)).2.2.snd_nhds
  have inc : ordinate J K p '' T ⊆ extrema (ordinate J K p) := by
    rintro _ ⟨i,m,rfl⟩
    exact s.extreme a b (sub m)
  have one := (extrema_countable _).isTotallyDisconnected _ inc (c.image _ ct)
  rcases T.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · exact ⟨0,by simp⟩
  exact ⟨_,fun _ w => one (mem_image_of_mem _ w) (mem_image_of_mem _ m)⟩

theorem byLevel.motion (s : byLevel J K p P Q)
    (a : ∀ i ∈ P, front J K p i) (b : ∀ j ∈ closure Q, front J K p j) :
    clearable (Chord.image J K p) P Q := by
  intro T sub c
  obtain ⟨k,eq⟩ := s.constant a (fun _ z => b _ (subset_closure z)) sub c
  exact (s _ sub c k eq).safe (fun _ u => a _ (sub u).1) b

end
end Tame.Level

end
