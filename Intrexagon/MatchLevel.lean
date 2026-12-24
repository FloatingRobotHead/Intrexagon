module

public import Intrexagon.OpenRule

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z l r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem OpenRule.at_lower (u : OpenRule J K p k P Q s)
    (b : Bond J K p j i) (e : ordinate J K p i = k) (m : Q ∈ 𝓝 j)
    (z : Flat (level J K p k) j) (v : FlexibleAt J K p k j) :
    ∀ᶠ x in 𝓝 i, x ∈ P → level J K p k x = 0 →
      ¬ Plus (orients (!s) (level J K p k)) x := by
  obtain ⟨a,ja,ai⟩ := exists_between b.lt
  have hi := b.high.mark e
  have lo := b.low.mark (b.on.trans e)
  unfold FlexibleAt at v
  rw [b.same] at v lo
  have c := v.cover lo z m (Iio_mem_nhds ja)
  have near := lim_planeSites hi
  have t := ((continuous_fst.tendsto _).comp near).eventually c
  have above := ((continuous_snd.tendsto _).comp near).eventually (lt_mem_nhds ai)
  filter_upwards [t,above,site_pos hi] with x h g f xp z0 plus
  obtain ⟨q,mq,y,my,on⟩ := h
  obtain ⟨r,d⟩ := markers_bond on (site z0 f) (lt_trans (show y < a from my) g)
  exact u x xp q mq r d (Or.inr (by simpa only [orients_not,plus_neg] using plus))

theorem OpenRule.at_higher (u : OpenRule J K p k P Q s)
    (b : Bond J K p j i) (e : ordinate J K p i = k) (m : P ∈ 𝓝 i)
    (z : Flat (level J K p k) i) (v : FlexibleAt J K p k i) :
    ∀ᶠ x in 𝓝 j, x ∈ Q → level J K p k x = 0 →
      ¬ Plus (orients s (level J K p k)) x := by
  obtain ⟨a,ja,ai⟩ := exists_between b.lt
  have hi := b.high.mark e
  have lo := b.low.mark (b.on.trans e)
  unfold FlexibleAt at v
  rw [b.same] at lo
  have c := v.cover hi z m (Ioi_mem_nhds ai)
  have near := lim_planeSites lo
  have t := ((continuous_fst.tendsto _).comp near).eventually c
  have below := ((continuous_snd.tendsto _).comp near).eventually (gt_mem_nhds ja)
  filter_upwards [t,below,site_pos lo] with x h g f xq z0 plus
  obtain ⟨q,mq,y,my,on⟩ := h
  obtain ⟨r,d⟩ := markers_bond (site z0 f) on (lt_trans g (show a < y from my))
  exact u q mq x xq r d (Or.inl plus)

theorem Bond.flex (b : Bond J K p j i) (e : ordinate J K p i = k)
    (v : Chosen (layer J k) K p w) :
    FlexibleAt J K p k j ∨ FlexibleAt J K p k i := by
  have a := b.low.mark (b.on.trans e)
  rw [b.same] at a
  unfold FlexibleAt
  rw [b.same]
  exact v.clean.one_here a (b.high.mark e) b.lt.ne

theorem point_flexible (v : Chosen (layer J k) K p w)
    (a : front J K p c) (b : front J K p j) (d : proj J K p c = proj J K p j)
    (e : ordinate J K p j = k) (ne : alt J K p c ≠ alt J K p j)
    (pin : c ∈ pins (level J K p k) w) : FlexibleAt J K p k j := by
  have z := a.mark ((congrArg Prod.snd d).trans e)
  rw [d] at z
  exact v.clean.free_here z (b.mark e) ne pin

theorem OpenRule.wing_stall (u : OpenRule J K p k (Ioo l r) Q s)
    (lr : l < r) (mj : j ∈ Q) (n : Q ∈ 𝓝 j) (mi : i ∈ Ioo l r)
    (b : Bond J K p j i) (e : ordinate J K p i = k)
    (flat : Flat (level J K p k) j) (free : FlexibleAt J K p k j)
    (bad : ¬ LowSafe J K p k (Ioo l r) j s) :
    ∃ c ∈ ({l,r} : Set ℝ), Bond J K p j c ∧ Stalls (level J K p k) (Ioo l r) s c w := by
  obtain ⟨c,h,t,g,f⟩ := u.low mi mj b e bad
  have ec := g.on.symm.trans (b.on.trans e)
  have mc := middle_boundary h t
  obtain ⟨y,z⟩ := f.pin (w := w) (continuous_signal (layer J k) K p)
    (g.high.level_iff.mpr ec) (middle_end lr mc) (u.at_lower g ec n flat free)
  rw [Bool.not_not] at z
  exact ⟨c,mc,g,y,f,z⟩

end
end Tame.Level

end
