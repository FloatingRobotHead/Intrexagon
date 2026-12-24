module
public import GeneralPosition
@[expose] public section
namespace WeakSakuma.Position
noncomputable section

def cut (t u : ℝ) := max (-t) (min u t)

theorem cut_zero (u : ℝ) : cut 0 u = 0 := by
  rw [cut,neg_zero,max_eq_left (min_le_right _ _)]

theorem cut_one {u : ℝ} (h : u ∈ Set.Icc (-1:ℝ) 1) : cut 1 u = u := by
  rw [cut,min_eq_left h.2,max_eq_right h.1]

private theorem bound {f : ℝ → ℝ} (h : LipschitzWith 1 f) (x y : ℝ) :
    |(f x - f y)/(x-y)| ≤ 1 ∧ f x - f y = (x-y) * ((f x - f y)/(x-y)) := by
  by_cases e : x = y
  · simp [e]
  have d : |f x - f y| ≤ |x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul x y
  rw [abs_div,div_le_one (abs_pos.mpr (sub_ne_zero.mpr e)),mul_div_cancel₀ _ (sub_ne_zero.mpr e)]
  exact ⟨d,rfl⟩

theorem cut_width_slope (t r u : ℝ) :
    ∃ a ∈ Set.Icc (-1:ℝ) 1, cut t u - cut r u = (t-r)*a := by
  have neg : LipschitzWith 1 (fun x : ℝ => -x) := LipschitzWith.of_dist_le_mul fun x y => by simp
  have lip : LipschitzWith 1 (fun x => cut x u) := by
    simpa [cut] using neg.max (LipschitzWith.id.const_min u)
  obtain ⟨h,e⟩ := bound lip t r
  exact ⟨_,abs_le.mp h,e⟩

theorem cut_height_slope (t u w : ℝ) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, cut t u - cut t w = (u-w)*a := by
  have lip : LipschitzWith 1 (cut t) := (LipschitzWith.id.min_const t).const_max (-t)
  have mono : Monotone (cut t) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  obtain ⟨h,e⟩ := bound lip u w
  refine ⟨_,⟨?_,(le_abs_self _).trans h⟩,e⟩
  rcases le_total w u with le|le
  · exact div_nonneg (sub_nonneg.mpr (mono le)) (sub_nonneg.mpr le)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (mono le)) (sub_nonpos.mpr le)

def blend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t u : ℝ) (a b : E) :=
  (u - cut t u) • a + cut t u • b

def joinMap (δ : ℝ) (C D A B P Q : R3) (t u v : ℝ) :=
  (1-t) • C + t • D + δ • blend t u A B + δ • blend t v P Q

end
end WeakSakuma.Position
end
