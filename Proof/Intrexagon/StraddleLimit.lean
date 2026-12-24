module

public import Intrexagon.PairActivity
public import Intrexagon.OrderOnArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p i j k t : ℝ} {m : Mode}

theorem bond_limit (h : Faithful J) (hi : front J K p i) (hj : front J K p j)
    (ij : i < j) (ji : j < i+1)
    (a : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Bond J K p w.2 w.1) : Bond J K p j i := by
  obtain ⟨u,cu,b⟩ := exists_seq_forall_of_frequently a
  obtain ⟨_,zi,fi⟩ := hi.near tendsto_const_nhds cu.fst_nhds
  obtain ⟨_,zj,fj⟩ := hj.near tendsto_const_nhds cu.snd_nhds
  have same := tendsto_nhds_unique (fj.congr (fun n => (b n).same)) fi
  have le := le_of_tendsto_of_tendsto zj zi (Eventually.of_forall fun n => (b n).lt.le)
  refine ⟨hj,hi,same,le.lt_of_ne ?_⟩
  intro eq
  apply marks_differ h ij ji hi hj same.symm
  simp only [alt,ray,Function.comp_apply,map_sub,inv_inj,sub_left_inj] at eq ⊢
  exact eq.symm

theorem pin_level (hi : front J K p i) (hj : front J K p j)
    (miss : ¬ Full (level J K p k) j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), Bond J K p w.2 w.1 → ordinate J K p w.1 = k := by
  have sw : Tendsto Prod.swap (𝓝 (i,j)) (𝓝 (j,i)) := continuous_swap.tendsto _
  rcases not_and_or.mp miss with a|a
  · filter_upwards [sw.eventually (pin_up hj hi a)] with w d b
    exact (d b.same).1
  filter_upwards [sw.eventually (pin_down hj hi a)] with w d b
  exact (d b.same).1

theorem signed_limit (b : Bond J K p j i) (s : Signed m k) (e : ordinate J K p i = k)
    (gap : NonflatGap (level J K p k) i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p m w.1 w.2) :
    StraddleB J K p m i j := by
  apply b.act e s
  by_cases full : Full (level J K p k) j i
  · exact active_of_full full gap
  apply active_limit gap
  exact (h.and_eventually (pin_level b.high b.low full)).mono fun _ a =>
    a.1.act (a.2 a.1.bond) s

theorem ordinary_B_limit (b : Bond J K p j i) (e : ordinate J K p i ≠ 0)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p .plane w.1 w.2) :
    StraddleB J K p .plane i j := by
  obtain ⟨u,cu,q⟩ := exists_seq_forall_of_frequently h
  have cy : Tendsto (fun n => ordinate J K p (u n).1) atTop (𝓝 (ordinate J K p i)) :=
    (b.high.near tendsto_const_nhds cu.fst_nhds).2.2.snd_nhds
  apply b.ordinary e
  exact ordinary_limit cu.snd_nhds cu.fst_nhds
    ((cy.eventually (eventually_ne_nhds e)).mono fun n ne => (q n).ordinary ne)

theorem straddle_limit (f : Faithful J) (hi : front J K p i) (hj : front J K p j)
    (ij : i < j) (ji : j < i+1)
    (gap : Signed m (ordinate J K p i) → NonflatGap (level J K p (ordinate J K p i)) i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p m w.1 w.2) :
    StraddleB J K p m i j := by
  have b := bond_limit f hi hj ij ji (h.mono fun _ z => z.bond)
  by_cases s : Signed m (ordinate J K p i)
  · exact signed_limit b s rfl (gap s) h
  have ne : ordinate J K p i ≠ 0 := fun z => s (Or.inl z)
  cases m with
  | straight => exact (s (Or.inr rfl)).elim
  | plane => exact ordinary_B_limit b ne h

theorem Chosen.not_flat (h : Chosen J K p t) (fail : ¬ View.BoxAt K t) :
    ¬ Flat (signal J K p) t := by
  obtain ⟨A,e⟩ := frame_equiv h.faithful
  obtain ⟨x,hx⟩ := A.surjective (0,0,1)
  have nz : J.Y ≠ 0 := by
    intro n
    simp [e,n] at hx
  rw [signal_eq h.mark]
  exact fun v => fail (View.box_of_planar nz v)

theorem Chosen.cross_gap (h : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (it : i < t) (tj : t < j) (k : ℝ) : NonflatGap (level J K p k) i j := by
  by_cases z : k = 0
  · subst k
    rw [level_zero]
    by_contra none
    apply h.not_flat fail
    filter_upwards [Ioo_mem_nhds it tj] with u hu
    exact by_contra fun nz => none ⟨u,hu,nz⟩
  refine ⟨t,⟨it,tj⟩,?_⟩
  intro zero
  apply z
  have e := (on_front h.mark).level_iff.mp zero
  rw [on_proj h.mark] at e
  exact e.symm

theorem Chosen.limit_B (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (hi : Chord.front J K p i) (hj : Chord.front J K p j)
    (it : i < t) (tj : t < j) (ji : j < i+1)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p m w.1 w.2) :
    StraddleB J K p m i j :=
  straddle_limit v.faithful hi hj (it.trans tj) ji (fun _ => v.cross_gap fail it tj _) h

end
end Tame.Level

end
