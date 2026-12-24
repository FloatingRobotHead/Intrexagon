module

public import Intrexagon.OffsetWitness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j u k x q : ℝ}
  {s : Bool} {m : Mode} {g : ℝ → ℝ}

theorem active_side (h : Active g b d) (n : ¬ Full g d b) :
    ∃ s, Initial (orients s g) b d ∧ Far (orients s g) d b ∧ ¬ Plus (orients s g) b := by
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨true,e,f,fun z => n ⟨f,Or.inr ((minus_neg _ _).mpr z)⟩⟩
  exact ⟨false,e,f,fun z => n ⟨Or.inr ((plus_neg _ _).mp z),f⟩⟩

theorem line_continuous (U V : Pt) : Continuous (fun X => Chord.t U X V) := by
  unfold Chord.t det
  fun_prop

theorem Interlace.excursion (w : Interlace J K p a b c d)
    (v : Chosen (layer J k) K p t) (y : ordinate J K p b = k)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (act : Active (level J K p k) b d) (nf : ¬ Full (level J K p k) d b) :
    ∃ i x j, OffsetWitness J K p a c k i x j := by
  obtain ⟨s,init,sign,miss⟩ := active_side act nf
  have z := w.second.high.level_iff.mpr y
  have nz : level J K p k c ≠ 0 :=
    fun e => ne (y.trans (w.first.high.level_iff.mp e).symm)
  obtain ⟨q,mq,all,listed,near⟩ := initial_oriented (continuous_signal (layer J k) K p)
    w.order.jk w.order.kl z nz init miss
  have fq := w.inside q ⟨w.order.ij.trans mq.1,mq.2⟩
  have hq : ordinate J K p q = ordinate J K p b :=
    (fq.level_iff.mp (all q ⟨mq.1.le,le_rfl⟩)).trans y.symm
  have cp : Tendsto (proj J K p) (𝓝 q) (𝓝 (proj J K p q)) :=
    (fq.near tendsto_const_nhds tendsto_id).2.2
  by_cases col : Chord.t (proj J K p b) (proj J K p q) (proj J K p c) = 0
  · have same := same_on_line col hq ne
    obtain ⟨x,⟨mx,pos⟩,other⟩ :=
      (near.and_eventually (cp.snd_nhds.eventually (eventually_ne_nhds (hq.trans_ne ne)))).exists
    by_cases bad : Chord.t (proj J K p b) (proj J K p x) (proj J K p c) = 0
    · exact w.rematch v y mq same listed all sign mx pos other bad
    have fx := w.inside x ⟨w.order.ij.trans mx.1,mx.2⟩
    exact ⟨b,x,d,w.order,mx.1,mx.2,fx,w.second,y,allowed_excursion fx pos sign,bad⟩
  obtain ⟨x,⟨mx,pos⟩,off⟩ := (near.and_eventually
    (((line_continuous _ _).tendsto _).comp cp |>.eventually (eventually_ne_nhds col))).exists
  have fx := w.inside x ⟨w.order.ij.trans mx.1,mx.2⟩
  exact ⟨b,x,d,w.order,mx.1,mx.2,fx,w.second,y,allowed_excursion fx pos sign,off⟩

theorem Interlace.select (w : Interlace J K p a b c d) (dc : LevelChoices J K p m)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (bact : StraddleB J K p m b d) (nf : ¬ CompletePair J K p m d b) :
    ∃ i x j, OffsetWitness J K p a c (ordinate J K p b) i x j := by
  have sg : Signed m (ordinate J K p b) := by
    cases m with
    | straight => exact Or.inr rfl
    | plane => exact Or.inl (by_contra fun nz => nf (Or.inl (bact.ordinary nz)))
  have miss : ¬ Full (level J K p (ordinate J K p b)) d b :=
    fun z => nf (Or.inr ⟨sg,z⟩)
  have ext : ordinate J K p b ∈ extrema (ordinate J K p) :=
    by_contra fun e => miss (full_of_both (nonextreme w.second.high rfl e))
  have o := w.order
  obtain ⟨u,v⟩ := dc _ sg ext b ⟨(sub_lt_iff_lt_add.mpr o.pi).trans o.ij,
    o.jk.trans (o.kl.trans o.lp)⟩ w.second.high rfl
  exact w.excursion v rfl ne (bact.act rfl sg) miss

end
end Tame.Level

end
