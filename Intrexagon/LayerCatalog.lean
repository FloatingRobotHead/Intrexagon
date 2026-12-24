module

public import Intrexagon.ReturnPairs
public import Intrexagon.GenericSeparation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Similar (J : Camera) (K : Knot) (p r : ℝ) :=
  J.L (K.curve p) = J.L (K.curve r) ∧ J.Y (K.curve p) = J.Y (K.curve r)

variable {J : Camera} {K : Knot} {t p r w k : ℝ} {C : Set ℝ}

theorem faithful_layer (h : Faithful J) (k : ℝ) : Faithful (layer J k) := by
  intro i a b c
  apply h i a b
  change J.L i = 0 at a
  simpa [layer,a] using c

theorem Similar.back (s : Similar J K p r) : Similar J K.back (-p) (-r) := by
  simpa [Similar,Knot.back] using s

theorem Similar.signal (s : Similar J K p r) (k : ℝ) :
    level J K p k = level J K r k := by
  funext i
  simp [level_apply,ray,s.1,s.2]

theorem Similar.ordinate (s : Similar J K p r) :
    Level.ordinate J K p = Level.ordinate J K r := by
  funext i
  simp [Level.ordinate,proj,alt,ray,s.1,s.2]

theorem Similar.front (s : Similar J K p r) (i : ℝ) :
    Chord.front J K p i ↔ Chord.front J K r i := by
  simp [Chord.front,ray,s.1]

theorem Family.layer_clean (h : Family J K t C) (r k w : ℝ) :
    ∀ᶠ q : C in residual C, Similar J K q r → NoTies (layer J k) K q w := by
  filter_upwards [clean_generic (J.X.continuous.comp K.continuous)
    (J.L.continuous.comp K.continuous) (catalog_countable (Chord.level J K r k) w) h.misses] with q a e
  rw [← e.signal] at a
  exact a

theorem Family.layer_clean_both (h : Family J K t C) (r k w : ℝ) :
    ∀ᶠ q : C in residual C, Similar J K q r →
      NoTies (layer J k) K q w ∧ NoTies (layer J k) K.back (-q.val) (backwards w) := by
  let e := (Homeomorph.neg ℝ).image C
  have rev := (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
    (h.back.layer_clean (-r) k (backwards w))
  filter_upwards [h.layer_clean r k w,rev] with q a b s
  exact ⟨a s,b s.back⟩

theorem Family.rational (h : Family J K t C) (par : Parallel J K C) {q : ℝ} (mq : q ∈ C) :
    ∃ r : ℚ, Similar J K q r := by
  have z : Flat (signal J K q) q := by rw [h.plane mq]; exact h.level q mq
  obtain ⟨a,b,⟨aq,qb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((par q mq).and z)
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn (aq.trans qb)
  obtain ⟨d,f⟩ := sub (show (r:ℝ) ∈ Ioo a b from ⟨ar,rb⟩)
  exact ⟨r,by symm; simpa [ray,map_sub,sub_eq_zero] using d,
    by symm; simpa [signal,ray,map_sub,sub_eq_zero] using f⟩

theorem Chosen.translate (v : Chosen J K p t) (s : ∀ᶠ q in 𝓝 p, J.L (ray K p q) = 0)
    (wp : w < p) (pw : p < w+1) (front : Chord.front J K p w)
    (e : ordinate J K p w = k) (tests : NoTies (layer J k) K p w ∧
      NoTies (layer J k) K.back (-p) (backwards w)) : Chosen (layer J k) K p w :=
  ⟨faithful_layer v.faithful k,wp,pw,front,front.level_iff.mpr e,
    ((lateral v s).layer k).flat,v.near,tests.1,tests.2⟩

end
end Tame.Level

end
