module

public import PicEqAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Displacement Split Set
noncomputable section

variable {K : Knot} (D : ConeTest K) {P : Set Space}

private theorem sweep_side (E : PlaneEquation P) {z : TestPoint D.τ} {i : Fin 6} {s c : ℝ}
    (hc : Allowed (upAt (fun t => E.H (K.curve t) - E.d) (D.time z i))
      (downAt (fun t => E.H (K.curve t) - E.d) (D.time z i)) c)
    (pos : 0 < s * c) : D.side E.H E.d z i s := by
  unfold side upAt
  rcases mul_pos_iff.mp pos with ⟨hs,hc'⟩ | ⟨hs,hc'⟩
  · exact closure_mono (fun _ h => mul_pos hs h) (hc.1 hc')
  · exact closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) (hc.2 hc')

variable {p : D.B} {E : PlaneEquation P} (h : D.Universal p P E)
    (z : D.S) (inside : D.base z ∈ connectedComponent p)

include h inside in
theorem sweep_angles {w : Plane} (hit : D.cone E.H E.d z.val w) :
    ∃ (i j : Fin 6) (u v : ℝ), i < j ∧
      pairMix (D.unsigned z.val i) (D.unsigned z.val j) u v = w ∧
      (∀ a : ℝ, 0 < a * u → D.side E.H E.d z.val i (a * Model.orient i)) ∧
      (∀ a : ℝ, 0 < a * v → D.side E.H E.d z.val j (a * Model.orient j)) := by
  obtain ⟨on,sp⟩ := h.1 z inside
  obtain ⟨r,s,ne,cover⟩ :=
    cone_two_active E.plane on sp
  have ordered {p q : Vertex → Prop} (hh : Covers p q r s) :
      ∃ i j : Vertex, i < j ∧ Covers p q i j := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨r,s,lt,hh⟩
    · exact ⟨s,r,gt,fun k hk => (hh k hk).symm⟩
  obtain ⟨i,j,lt,cov⟩ := ordered cover
  obtain ⟨c,hc,eq⟩ := hit
  rw [mix_eq_pair lt.ne cov _ hc] at eq
  refine ⟨i,j,Model.orient i * c i,Model.orient j * c j,lt,?_,?_,?_⟩
  · rw [← eq]
    apply Prod.ext <;> simp [pairMix,cols,signedCols,unsigned] <;> ring
  · exact fun a ha => D.sweep_side E (z := z.val) (i := i) (hc i) (by rwa [mul_assoc])
  · exact fun a ha => D.sweep_side E (z := z.val) (i := j) (hc j) (by rwa [mul_assoc])

variable (reg : D.Regular)
include h inside reg

theorem sweep_dets {w : Plane} (hit : D.cone E.H E.d z.val w) :
    ∃ i j : Fin 6, i < j ∧
      (∀ a : ℝ, 0 < a * det w (D.unsigned z.val j) →
        D.side E.H E.d z.val i (a * Model.orient i)) ∧
      (∀ a : ℝ, 0 < a * det (D.unsigned z.val i) w →
        D.side E.H E.d z.val j (a * Model.orient j)) := by
  obtain ⟨i,j,u,v,ij,eq,si,sj⟩ := D.sweep_angles h z inside hit
  have pos : 0 < det (D.unsigned z.val i) (D.unsigned z.val j) :=
    sub_pos.mpr ((D.sectors_at reg z).det i j ij)
  obtain ⟨eu,ev⟩ := cramer_unique pos.ne' eq
  refine ⟨i,j,ij,fun a ha => si a ?_,fun a ha => sj a ?_⟩
  · rw [← eu,← mul_div_assoc]
    exact div_pos ha pos
  · rw [← ev,← mul_div_assoc]
    exact div_pos ha pos

theorem axis_signs {x y : ℝ} {rev : Bool} (ax : NearAxis (D.unsigned z.val) rev x y)
    (hit : D.cone E.H E.d z.val (x,y)) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev ∧ j ≠ 5 then -1 else 1) * Model.orient i) ∧
      D.side E.H E.d z.val j ((if ¬ rev ∧ i ≠ 0 then -1 else 1) * Model.orient j) := by
  obtain ⟨i,j,ij,si,sj⟩ := D.sweep_dets h z inside reg hit
  obtain ⟨hx,hy,axis⟩ := ax
  have sec := D.sectors_at reg z
  have flip (u v : Plane) : -det u v = det v u := by unfold det; ring
  refine ⟨i,j,ij,si _ ?_,sj _ ?_⟩
  all_goals cases rev <;> simp at axis ⊢
  · exact axis j (by omega)
  · by_cases e : j = 5
    · simp [e,det,sec.Dx,mul_pos hx sec.Dy]
    rw [if_neg e,flip]
    exact axis j (by omega)
  · by_cases e : i = 0
    · simp [e,det,sec.Vy,mul_pos sec.Vx hy]
    rw [if_neg e,flip]
    exact axis i (by omega)
  · exact axis i (by omega)

end
end Tame.Ray.Box.ConeTest

end
