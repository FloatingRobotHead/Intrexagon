module
public import VertexLink

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal unitInterval
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

theorem starRay_prod :
    Continuous (fun p : ↥(D.opposite v) × I => D.starRay v p.1.val p.1.property.1 p.2) :=
  D.continuous_starRay v continuous_fst.subtype_val continuous_snd (fun p => p.1.property.1)

theorem starRay_inj (u w : ↥(D.opposite v)) (s t : I)
    (eq : D.starRay v u.val u.property.1 s = D.starRay v w.val w.property.1 t) :
    s = t ∧ (s ≠ 0 → u = w) := by
  have st : s = t := by
    have ht := congrArg (fun x => (D.e.symm x).val v) eq
    simp only [D.starRay_height] at ht
    exact Subtype.ext (sub_right_injective ht)
  refine ⟨st,?_⟩
  subst t
  intro nz
  have pos : s.val ≠ 0 := fun e => nz (Subtype.ext e)
  apply Subtype.ext
  apply D.e.symm.injective
  ext i
  have hi := congrArg (fun x => (D.e.symm x).val i) eq
  simp only [D.starRay_coord,add_right_inj] at hi
  exact mul_left_cancel₀ pos hi

theorem starRay_exists (ne : Nonempty ↥(D.opposite v)) (x : H.B.X) (h : x ∈ D.star v) :
    ∃ (u : ↥(D.opposite v)) (t : I), D.starRay v u.val u.property.1 t = x := by
  let p := D.e.symm x
  by_cases hp : p = D.tip v
  · obtain ⟨u⟩ := ne
    exact ⟨u,0,by rw [starRay_zero,starTip,← hp]; exact D.e.apply_symm_apply _⟩
  have small : p.val v < 1 := by
    have h := (StarGraph.common_le p (D.tip v) v).trans_lt (Position.common_lt hp)
    simpa [tip,Tower.Complex.vertex,min_lt_iff] using h
  let b (i : D.V) := if i = v then p.val v else 0
  have b0 (i) : 0 ≤ b i := ite_nonneg (D.K.nonneg _ p.property v) le_rfl
  have le (i) : b i ≤ p.val i := by
    by_cases h : i = v
    · simp [b,h]
    simpa only [b,ite_eq_right h] using D.K.nonneg _ p.property i
  have mass : ∑ i, b i = p.val v := by simp [b]
  have lt := mass.trans_lt small
  let a := Position.trim p b b0 le lt
  let t : I := ⟨1 - ∑ i, b i,sub_nonneg.mpr lt.le,sub_le_self _ (Finset.sum_nonneg fun i _ => b0 i)⟩
  have off := Position.trim_support b0 le lt
  have oa : D.e a ∈ D.opposite v := by
    refine ⟨⟨x,h,?_⟩,?_⟩
    · intro i hi
      rw [D.in_star_iff,D.e.symm_apply_apply] at hi
      exact (D.in_star_iff x i).mpr (mt (off i) hi)
    rw [D.in_star_iff,D.e.symm_apply_apply]
    simp [a,Position.trim,b]
  refine ⟨⟨D.e a,oa⟩,t,?_⟩
  apply D.e.symm.injective
  ext i
  rw [D.starRay_coord,D.e.symm_apply_apply]
  change (1 - t.val) * (if i = v then 1 else 0) + t.val * ((p.val i - b i) / t.val) = p.val i
  rw [mul_div_cancel₀ _ (show t.val ≠ 0 from (sub_pos.mpr lt).ne')]
  simp [b,t,mass,mul_ite]

end
end WeakSakuma.Presentation.Rise.Triangulation
end
