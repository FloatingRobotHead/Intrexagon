module

public import Intrexagon.HalfInterval

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def UniformSide (J : Camera) (K : Knot) (p : ℝ) (s : Bool) (D : Set ℝ) :=
  ∀ i ∈ D, ¬ Minus (orients s (level J K p 0)) i

variable {a b c d p t u L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ} {g : ℝ → ℝ}
  {s z : Bool}

theorem uniform_value (h : ¬ Minus g u) : 0 ≤ g u :=
  not_lt.mp fun n => h (frequently_iff.mpr (fun m => ⟨u,mem_of_mem_nhds m,n⟩))

theorem uniform_sign (h : ¬ Minus (orients s g) u)
    (e : 0 < orients z g u) : z = s := by
  have y := uniform_value h
  cases s <;> cases z <;> first | rfl | (simp [orients] at e y; linarith)

theorem uniform_available (h : ¬ Minus (orients s g) a) (nf : ¬ Flat g a) :
    Far (orients s g) a c := by
  left
  by_contra n
  apply nf
  have f := flat_iff.mpr ⟨n,h⟩
  cases s with
  | true => exact f
  | false => simpa [orients] using f.neg

theorem uniform_other (fb : front J K p b) (nb : ordinate J K p b ≠ 0)
    (h : ¬ Minus (orients s (level J K p 0)) b)
    (av : Far (orients s (level J K p 0)) a c) :
    Allowed (level J K p 0) a c (ordinate J K p b - 0) := by
  have e := uniform_value h
  have b0 := (near_ordinate (k := 0) fb).self_of_nhds
  cases s with
  | true =>
    exact Or.inl ⟨sub_pos.mpr ((not_lt.mp (fun x => e.not_gt (b0.2.mpr x))).lt_of_ne nb.symm),av⟩
  | false =>
    simp only [orients,Bool.false_eq_true,↓reduceIte,Pi.neg_apply,neg_nonneg] at e
    exact Or.inr ⟨sub_neg.mpr ((not_lt.mp (fun x => e.not_gt (b0.1.mpr x))).lt_of_ne nb),av⟩

theorem BPair.uniform_flat (B : BPair J K p m b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (ma : a ∈ Ico L b) (mc : c ∈ Ioo b d) (dr : d ≤ R)
    (side : UniformSide J K p s (Ico a d))
    (f : Bond J K p a c) (y : ordinate J K p c = 0) :
    Flat (level J K p 0) a := by
  have lb := ma.1.trans ma.2.le
  have br := B.lt.le.trans dr
  by_contra nf
  have av : Far (orients s (level J K p 0)) a c :=
    uniform_available (side _ ⟨le_rfl,ma.2.trans B.lt⟩) nf
  have sg : Signed m 0 := Or.inl rfl
  by_cases q : ordinate J K p b = 0
  · have d0 : Distinguished J K p m (ordinate J K p b) := ⟨Or.inl q,Or.inl q⟩
    have w := (r.interlace ma.1 ma.2 mc.1 mc.2 dr f B.active.bond).shared v.reg v.levels.1
      (q.trans y.symm) d0
    have h := B.active.act q sg
    obtain ⟨z,init,has⟩ : ∃ z, Initial (orients z (level J K p 0)) b d ∧
        Far (orients z (level J K p 0)) d b := by
      rcases h with e|e
      · exact ⟨true,e⟩
      exact ⟨false,e⟩
    obtain ⟨u,⟨bu,ud⟩,pos⟩ := init.2 d ⟨B.lt,le_rfl⟩ init.1
    obtain rfl := uniform_sign (side _ ⟨(ma.2.trans bu).le,ud⟩) pos
    rw [q] at w
    exact v.absent (w.initial init has av)
  exact toward_other v r B dr (Ico_subset_Icc_self ma) mc f sg y q
    (uniform_other (r.live _ ⟨lb,br⟩) q (side _ ⟨ma.2.le,B.lt⟩) av)

theorem uniform_final (side : UniformSide J K p s (Ico a c))
    (gap : NonflatGap (level J K p 0) a c) (miss : ¬ StraddleF J K p m a c)
    (f : Bond J K p a c) (y : ordinate J K p c = 0) :
    Flat (level J K p 0) a := by
  obtain ⟨z,fin⟩ := final_exists gap
  obtain ⟨u,⟨au,uc⟩,pos⟩ := fin.occurs
  obtain rfl := uniform_sign (side _ ⟨au.le,uc⟩) pos
  by_contra nf
  exact miss (fin.force (Or.inl rfl) f y
    (uniform_available (side _ ⟨le_rfl,au.trans uc⟩) nf))

theorem TerminalB.flat_offender (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (dr : d ≤ R)
    (ma : a ∈ D) (mc : c ∈ D) (side : UniformSide J K p s (Ico a (max c d)))
    (f : Bond J K p a c) (y : ordinate J K p c = 0) :
    Flat (level J K p 0) a := by
  rcases lt_or_ge c d with cd|dc
  · rw [max_eq_right cd.le] at side
    exact B.toBPair.uniform_flat r v ⟨la,ab⟩ ⟨bc,cd⟩ dr side f y
  rw [max_eq_left dc] at side
  obtain ⟨u,⟨bu,uc⟩,pos⟩ := B.toBPair.through (Or.inl rfl : Signed m 0) dc
  exact uniform_final side ⟨u,⟨ab.trans bu,uc⟩,pos⟩ (B.containing ma mc ab.le dc) f y

end
end Tame.Level

end
