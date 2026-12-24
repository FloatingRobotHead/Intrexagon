module

public import Intrexagon.ReverseCrossing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j u k x L l r R h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ}

theorem initial_restrict (z : Initial (orients s g) h r) (tr : t ≤ r)
    (gap : NonflatGap g h t) : Initial (orients s g) h t := by
  obtain ⟨i,m,n⟩ := gap
  exact ⟨⟨i,m,mt (orients_zero _ _ _).mp n⟩,fun j y => z.2 _ ⟨y.1,y.2.trans tr⟩⟩

theorem gap_before_level (v : front J K p t) (ht : h < t)
    (n : ordinate J K p t ≠ k) : NonflatGap (level J K p k) h t := by
  have nz : level J K p k t ≠ 0 := fun x => n (v.level_iff.mp x)
  have w := (continuous_signal (layer J k) K p).continuousAt.eventually_ne nz
  exact ((show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo h t from Ioo_mem_nhdsLT ht).and
    (w.filter_mono nhdsWithin_le_nhds)).exists

theorem zero_access (b0 : t ∈ bothSet (signal J K p)) (e : ordinate J K p l = 0) :
    CompletePair J K p m t l := by
  right
  rw [e,level_zero]
  exact ⟨Or.inl rfl,Or.inl b0.2.1,Or.inl ((plus_neg _ _).mpr b0.2.2)⟩

theorem flat_denies (z : Flat g a) (v : Flat g h) : ¬ Far (orients s g) a h := by
  cases s with
  | true => exact not_or.mpr ⟨(flat_iff.mp z).1,(flat_iff.mp v).2⟩
  | false => exact not_or.mpr ⟨(flat_iff.mp z.neg).1,(flat_iff.mp v.neg).2⟩

theorem UpperCut.on (b : UpperCut J K p L l t) (v : Chosen J K p t) :
    ordinate J K p l = 0 := b.bond.on.symm.trans (chosen_zero v)

theorem UpperCut.before (b : UpperCut J K p L l t) (w : Stable J K p L t R)
    (v : Survey J K p t m) (ma : a ∈ Icc L l) (mh : h ∈ Ioo l t)
    (f : Bond J K p a h) (sg : Signed m k) (y : ordinate J K p h = k)
    (one : k = 0 → t ∈ bothSet (signal J K p))
    (init : Initial (orients s (level J K p k)) h t) :
    ¬ Access J K p k s a h := by
  have al := ma.2.lt_of_ne (by
    rintro rfl
    exact f.lt.not_ge (b.top h ⟨mh.1,mh.2.le⟩ (f.same.symm.trans b.bond.same.symm)).le)
  have vl := b.on w.v
  have il := w.interlace ma.1 al mh.1 mh.2 w.tr.le f b.bond
  by_cases e : k = 0
  · rw [e] at sg y one init ⊢
    have z : Shared J K p a l h t 0 m := ⟨il,sg,vl,y,t,by rw [layer_zero]; exact w.v⟩
    obtain ⟨x,m,p⟩ := init.2 t (right_mem_Ioc.mpr mh.2) init.1
    exact fun u => v.absent (z.occurs (zero_access (one rfl) vl) u
      ⟨mh.1.trans m.1,m.2⟩ p)
  subst k
  obtain rfl := sg.resolve_left e
  rcases le_or_gt (orients s (level J K p (ordinate J K p h)) t) 0 with n|pos
  · exact w.far_side v il ma.1 e init n
  have guard0 : BPair J K p .straight l t := by
    rcases b.guard with g|g
    · exact ⟨mh.1.trans mh.2,Or.inl g⟩
    have x := g h ⟨ma.1.trans_lt (al.trans mh.1),mh.2⟩
    exact (e (by change alt J K p h * signal J K p h = 0; rw [x,mul_zero])).elim
  intro a0
  apply toward_other v w.toTarget guard0 w.tr.le ma mh f (.inr rfl) rfl
    (vl.trans_ne (Ne.symm e))
  rw [vl,← chosen_zero w.v]
  exact allowed_excursion w.v.front pos a0

end
end Tame.Level

end
