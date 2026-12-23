module

public import Intrexagon.Corollaries.BridgeBound

@[expose] public section

namespace Tame.Curvature
open Set
noncomputable section

/-- Every nontrivial continuous knot, including a wild knot, has polygonal
total curvature strictly greater than four pi. -/
theorem universal_fary_milnor (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) :
    ENNReal.ofReal (4 * Real.pi) < totalCurvature K := by
  obtain ⟨t, ord, mem, tr⟩ := Tame.universal_certificate K kn
  have h := certificate_total_curvature tr
  have pos : 0 < turn6 (K.curve ∘ t) :=
    (by positivity : 0 < 4 * Real.pi).trans h
  apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff pos).mpr h)
  unfold totalCurvature
  exact le_iSup_of_le 3
    (le_iSup_of_le t (le_iSup_of_le ord (le_iSup_of_le mem le_rfl)))

end
end Tame.Curvature

namespace Tame.ClassicalKnots
open Set Direct
noncomputable section

/-- The explicitly defined second hull is nonempty for every nontrivial
continuous knot, including wild knots. -/
theorem universal_second_hull (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) :
    (Hull.secondHull K).Nonempty := by
  obtain ⟨_, _, _, _, P, Q, _, seg⟩ :=
    Hull.of_six_points (Tame.universal_certificate K kn)
  exact ⟨P, by simpa only [edge_zero] using (seg 0 ⟨le_rfl, zero_le_one⟩)⟩

/-- The explicitly defined second hull contains a nondegenerate segment
for every nontrivial continuous knot. -/
theorem universal_second_hull_segment (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧
      ∀ u ∈ Icc (0 : ℝ) 1, edge P Q u ∈ Hull.secondHull K := by
  obtain ⟨_, _, _, _, P, Q, w, seg⟩ :=
    Hull.of_six_points (Tame.universal_certificate K kn)
  exact ⟨P, Q, w.1, seg⟩

/-- Every plane through the resulting segment has two excursions on one
side, with contact endpoints; adjacent excursions may share an endpoint. -/
theorem universal_second_hull_contacts (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 →
        Hull.Excursions (fun t => H (K.curve t) - H (edge P Q u)) ∨
        Hull.Excursions (fun t => H (edge P Q u) - H (K.curve t)) := by
  obtain ⟨_, _, _, _, P, Q, w, seg⟩ :=
    Hull.of_six_points (Tame.universal_certificate K kn)
  exact ⟨P, Q, w.1, fun u hu H h => Hull.actual_contacts (seg u hu H h)⟩

/-- Some plane has six separated contacts with any nontrivial continuous
knot, without a tameness assumption. -/
theorem universal_milnor_six_intersections (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (t x : Fin 6 → ℝ), H ≠ 0 ∧ StrictMono t ∧
      t 5 < t 0 + 1 ∧ (∀ i, H (K.curve (t i)) ≠ s) ∧
      (∀ i, t i < x i ∧ x i < (if i = 5 then t 0 + 1 else t (i + 1))) ∧
      ∀ i, H (K.curve (x i)) = s := by
  obtain ⟨t, ord, mem, tr⟩ := Tame.universal_certificate K kn
  obtain ⟨H, s, nz, h0, h1, h2, h3, h4, h5⟩ := alternating_plane tr
  simp only [Function.comp_apply] at h0 h1 h2 h3 h4 h5
  let g := fun r => H (K.curve r)
  have cg : Continuous g := H.continuous_of_finiteDimensional.comp K.continuous
  have width : t 5 < t 0 + 1 := by linarith [(mem 0).1, (mem 5).2]
  have cr (i : Fin 6) :
      ∃ y ∈ Ioo (t i) (if i = 5 then t 0 + 1 else t (i + 1)), g y = s := by
    apply cross cg
    · fin_cases i <;> first | exact width | exact ord (by decide)
    fin_cases i <;> simp [g, K.periodic (t 0)] <;>
      first | exact Or.inl ⟨by assumption, by assumption⟩
            | exact Or.inr ⟨by assumption, by assumption⟩
  choose x hx eq using cr
  refine ⟨H, s, t, x, nz, ord, width, ?_, hx, eq⟩
  intro i
  fin_cases i <;> first | apply ne_of_lt; assumption
                         | apply ne_of_gt; assumption

/-- Some plane contains six pairwise distinct points of every nontrivial
continuous knot, including wild knots. -/
theorem universal_six_distinct_coplanar_points (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (p : Fin 6 → Space), H ≠ 0 ∧
      Function.Injective p ∧
      ∀ i, p i ∈ range K.curve ∧ H (p i) = s := by
  obtain ⟨H, s, t, x, nz, _, _, _, arc, cut⟩ :=
    universal_milnor_six_intersections K kn
  have order : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := (arc i.castSucc).2
    have l := (arc i.succ).1
    fin_cases i <;> exact lt_trans (by simpa using h) l
  have width : x 5 < x 0 + 1 := by
    have w : x 5 < t 0 + 1 := by simpa using (arc 5).2
    linarith [(arc 0).1]
  have pair {i j : Fin 6} (h : i < j) :
      K.curve (x i) ≠ K.curve (x j) := by
    apply Ray.knot_distinct K (order h)
    have l := order.monotone (Fin.zero_le i)
    have r := order.monotone (Fin.le_last j)
    change x j ≤ x 5 at r
    linarith
  refine ⟨H, s, K.curve ∘ x, nz, ?_,
    fun i => ⟨⟨x i, rfl⟩, cut i⟩⟩
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (pair h e).elim
  · exact h
  · exact (pair h e.symm).elim

end
end Tame.ClassicalKnots
end
