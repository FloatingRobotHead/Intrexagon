module

public import PairTailGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ}

abbrev RowLabel := ℕ × SideIndex × Bool × ℚ × ℚ × ℚ × ℚ × ℚ

def rowTest (P : Space) (rev : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple)
    (v : ℕ → Fin 6 → ℝ) (color : ℕ → Bool) (a : RowLabel) (n : ℕ) : Prop :=
  let (i,j,b,c,C,s,t,w) := a
  let D := unitAxis (P - (z i).A)
  let l := along D
  let x := across D j
  unitAxis (P - (z n).A) = D ∧ v n 5 = v i 5 ∧ color n = b ∧
    (0:ℝ) < c ∧ (c:ℝ) < C ∧ (c:ℝ) < x ((z n).T rev) ∧
    c * μ n < slope l x P (z n).G ∧ slope l x P (z n).G < slope l x P (z n).V ∧
    slope l x P (z n).V < C * μ n ∧
    l ((z n).V-P) < s ∧ (s:ℝ) < t ∧ (t:ℝ) < l ((z n).G-P) ∧
    (if rev then v n 3 < w ∧ (w:ℝ) < v n 4 else v n 4 < w ∧ (w:ℝ) < v n 3)

theorem RowLifts.labels (h : RowLifts A E m rev z P v)
    (straight : StraightRows A E m rev z P v)
    (color : ℕ → Bool) (k : ℕ → ℕ) (mk : StrictMono k) :
    ∃ a, ∃ᶠ n in atTop, rowTest P rev (A.μ m) z v color a (k n) := by
  obtain ⟨r,u,y,off,line⟩ := straight k mk
  let U := longitudinal r.A r.W r.Z (A.p m)
  let D := unitAxis U
  let l := along D
  obtain ⟨j,pos⟩ := transverse_positive off
  let x := across D j
  have hl : 0 < l U := (norm_pos_iff.mpr r.nonzero).trans_eq (along_axis r.nonzero).symm
  have hx : x U = 0 := across_axis r.nonzero j
  have axis : ∀ᶠ i in atTop, x ((z (k (r.φ i))).A - (z (k (r.φ i))).P) = 0 := by
    filter_upwards [line] with i hi
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hi
    rw [h.fixed,← neg_sub,← ha,map_neg,map_smul,show x (longitudinal r.A r.W r.Z _) = 0 from hx,
      smul_zero,neg_zero]
  obtain ⟨lo,hi,hlo,gap,bounds⟩ := r.tracks.straight_bounds l x hl hx r.order.1.le
    r.order.2.1 r.order.2.2 pos axis
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_min hlo pos)
  obtain ⟨C,hC,_⟩ := exists_rat_btwn (lt_add_one hi)
  have cC := (hc'.trans_le (min_le_left _ _)).trans (gap.trans hC)
  have sep := mul_lt_mul_of_pos_right (sub_lt_sub_right r.order.2.2 r.a) hl
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn sep
  obtain ⟨t,st,ht⟩ := exists_rat_btwn hs'
  have side := ((x.continuous_of_finiteDimensional.tendsto _).comp
    r.tracks.transverse).eventually_const_lt (hc'.trans_le (min_le_right _ _))
  have early := (r.tracks.long_middle l).eventually_lt_const hs
  have late := (r.tracks.long_last l).eventually_const_lt ht
  have dir := (r.axis_const y.fixed line)
  obtain ⟨w,times⟩ := y.time_cut
  obtain ⟨i,di,ei,_⟩ := (dir.and times).exists
  obtain ⟨b,hb⟩ : ∃ b, ∃ᶠ n in atTop, color (k (r.φ n)) = b :=
    frequently_exists.mp (Frequently.of_forall fun _ => ⟨_,rfl⟩)
  refine ⟨(k (r.φ i),j,b,c,C,s,t,w),r.mono.tendsto_atTop.frequently ?_⟩
  have all := (side.and (bounds.and (early.and late)))
  apply (hb.and_eventually (dir.and (times.and all))).mono
  rintro n ⟨col,dn,⟨en,cut⟩,sign,⟨p,q,r'⟩,b₁,b₂⟩
  simp only [rowTest]
  change unitAxis (P - (z (k (r.φ i))).A) = D at di
  rw [di]
  simp only [Function.comp_apply,h.fixed] at p q r' b₁ b₂
  have pm := (A.sizes m (k (r.φ n))).2.2.1
  exact ⟨dn,en.trans ei.symm,col,hc,cC,sign,
    (mul_lt_mul_of_pos_right (hc'.trans_le (min_le_left _ _)) pm).trans p,
    q,r'.trans (mul_lt_mul_of_pos_right hC pm),b₁,st,b₂,cut⟩

end
end Tame.Ray.Box.Mixed.Sweep

end
