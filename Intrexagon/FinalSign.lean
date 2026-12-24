module

public import Intrexagon.UpperErrors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def FinalSign (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (a c : ℝ) :=
  Initial (orients s (level J K.back (-p) k)) (backwards c) (backwards a)

def Access (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (a c : ℝ) :=
  Far (orients s (level J K p k)) a c

variable {a b c d p k i j u h : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D : Set ℝ} {s : Bool}

theorem FinalSign.extend (f : FinalSign J K p k s b c) (ab : a ≤ b) :
    FinalSign J K p k s a c := extend_initial f (sub_le_sub_left ab _)

theorem Access.back (z : Access J K p k s i j) :
    Access J K.back (-p) k s (backwards i) (backwards j) := by
  cases s with
  | true => exact Or.imp back_plus back_minus z
  | false =>
    simp only [Access,orients,Bool.false_eq_true,↓reduceIte,Far,plus_neg,minus_neg] at z ⊢
    exact z.imp back_minus back_plus

theorem FinalSign.force (f : FinalSign J K p k s a c)
    (sg : Signed m k) (b : Bond J K p a c) (y : ordinate J K p c = k)
    (e : Access J K p k s a c) : StraddleF J K p m a c := by
  apply b.back.act (by rwa [back_ordinate]) sg
  have g := e.back
  cases s with
  | true => exact Or.inl ⟨f,g⟩
  | false => exact Or.inr ⟨f,g⟩

theorem level_final (con : IsPreconnected T)
    (z : ∀ i ∈ T, level J K p k i = 0)
    (gap : ∀ i ∈ T, NonflatGap (level J K p k) b i) :
    ∃ s, ∀ i ∈ T, FinalSign J K p k s b i := by
  have u := con.image backwards (continuous_const.sub continuous_id).continuousOn
  have q : initialChoice (level J K.back (-p) k) (backwards '' T) (backwards b) := by
    apply level_initial u
    · rintro _ ⟨i,m,rfl⟩
      rw [level,back_signal]; exact z _ m
    rintro _ ⟨i,m,rfl⟩
    exact (NonflatGap.back (J := layer J k) (gap _ m))
  rcases q with x|x
  · exact ⟨true,fun i m => x _ (mem_image_of_mem _ m)⟩
  exact ⟨false,fun i m => x _ (mem_image_of_mem _ m)⟩

theorem final_exists (h : NonflatGap (level J K p k) a c) :
    ∃ s, FinalSign J K p k s a c := by
  rcases initial_choice (NonflatGap.back (J := layer J k) h) with x|x
  · exact ⟨true,x⟩
  exact ⟨false,x⟩

theorem FinalSign.occurs (f : FinalSign J K p k s a c) :
    ∃ x ∈ Ioo a c, 0 < orients s (level J K p k) x := by
  obtain ⟨x,⟨cx,xa⟩,g⟩ := f.1
  obtain ⟨u,⟨cu,ua⟩,b⟩ := f.2 _ ⟨cx.trans xa,le_rfl⟩ f.1
  refine ⟨backwards u,⟨lt_sub_comm.mp ua,sub_lt_comm.mp cu⟩,?_⟩
  have eq := back_signal (layer J k) K p (backwards u)
  rw [back_back] at eq
  cases s <;> simpa [orients,level,eq] using b

theorem TerminalB.after (g : TerminalB J K p m D b d)
    (ma : a ∈ D) (mc : c ∈ D) (ab : a ≤ b) (dc : d ≤ c)
    (sg : Signed m k) (y : ordinate J K p c = k)
    (f : FinalSign J K p k s b c) (z : Bond J K p a c) :
    ¬ Access J K p k s a c :=
  fun u => g.containing ma mc ab dc ((f.extend ab).force sg z y u)

end
end Tame.Level

end
