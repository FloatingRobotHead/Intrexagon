module

public import Intrexagon.AxialCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

variable {V B X C D : Pt} {i j b x c d h u w : ℝ} {P : ℝ → Pt} {S : Set ℝ}

theorem along_point (V C : Pt) (u : ℝ) (P : Pt) :
    along V (point C V u) P = along V C P - u * norm2 V := by
  let L := Graph.form V.1 V.2
  have e : L V = norm2 V := along_norm V
  change L (P-(C+u • V)) = L (P-C) - _
  rw [← sub_sub,map_sub,map_smul,e,smul_eq_mul]

theorem intercept (V B X C : Pt) :
    across V C B * along V C X - across V C X * along V C B = t B X C * norm2 V := by
  let L := Graph.form V.1 V.2
  have e : L V = norm2 V := along_norm V
  have a := congrArg L (expand_det (B-C) V (X-C))
  rw [map_add,map_smul,map_smul,map_smul,e,det_turn V (X-C),smul_eq_mul,smul_eq_mul,
    smul_eq_mul,neg_mul,neg_add_eq_sub] at a
  exact a

theorem encircle (nz : V ≠ 0) (p : 0 < across V (point C V u) (P i))
    (n : across V (point C V u) (P j) < 0)
    (lo : 0 ≤ score (along V (point C V u) ∘ P) (across V (point C V u) ∘ P)
      (w*norm2 V) i j)
    (hi : 0 ≤ score (-(along V (point C V u) ∘ P)) (across V (point C V u) ∘ P)
      (w*norm2 V) i j) :
    t (P i) (P j) C / (across V C (P i) - across V C (P j)) ∈ Icc (u-w) (u+w) := by
  simp only [score,Pi.neg_apply,Function.comp_apply,across_point,along_point] at lo hi p n
  have h := sub_pos.mpr (n.trans p)
  have e := intercept V (P i) (P j) C
  constructor
  · apply (le_div_iff₀ h).mpr
    apply le_of_mul_le_mul_right _ (norm2_pos nz)
    linarith only [lo,e]
  apply (div_le_iff₀ h).mpr
  apply le_of_mul_le_mul_right _ (norm2_pos nz)
  linarith only [hi,e]

def safe (c d h v : ℝ) := 0 < v ∧ v < 1 ∧ v*d+(1-v)*c < h

theorem safe_near (z : safe c d h u) :
    ∃ w > 0, ∀ v ∈ Icc (u-w) (u+w), safe c d h v := by
  have g : Continuous (fun v : ℝ => v*d+(1-v)*c) := by fun_prop
  have m : ∀ᶠ v in 𝓝 u, safe c d h v :=
    (lt_mem_nhds z.1 : ∀ᶠ v in 𝓝 u, 0 < v).and
      ((gt_mem_nhds z.2.1 : ∀ᶠ v in 𝓝 u, v < 1).and ((g.tendsto _).eventually
        (gt_mem_nhds z.2.2)))
  obtain ⟨w,p,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  rw [Real.closedBall_eq_Icc] at k
  exact ⟨w,p,fun _ v => k v⟩

theorem high (hb : h < b) (hx : h < x) (a : 0 < f B C D) (g : 0 < s X C D)
    (z : safe c d h (t B X C / (f B C D + s X C D))) : Cross B X C D b x c d := by
  let M := f B C D + s X C D
  have pos : 0 < M := add_pos a g
  have tpos := (div_pos_iff_of_pos_right pos).mp z.1
  have qpos : 0 < q B X C D :=
    sub_pos.mpr ((div_lt_one pos).mp z.2.1)
  refine ⟨mul_pos a ?_,mul_pos a g,mul_pos a tpos,mul_pos a qpos⟩
  have k := mul_lt_mul_of_pos_right z.2.2 pos
  change (t B X C / M * d + (1-t B X C / M)*c) * M < h * M at k
  rw [add_mul,mul_right_comm,div_mul_cancel₀ _ pos.ne',mul_right_comm _ c,sub_mul,
    one_mul,div_mul_cancel₀ _ pos.ne',mul_comm _ d,mul_comm _ c] at k
  unfold r
  rw [sub_pos,lt_sub_iff_add_lt']
  exact k.trans (by
    rw [show h * M = h * f B C D + h * s X C D from mul_add _ _ _]
    exact add_lt_add (mul_lt_mul_of_pos_right hx a) (mul_lt_mul_of_pos_right hb g))

theorem high_chord (cf : ContinuousOn P S) (l : IsPreconnected S) (ne : D ≠ C)
    (m : point C (D-C) u ∈ interior (convexHull ℝ (P '' S)))
    (r : CleanCut P S (D-C) (point C (D-C) u)) (z : safe c d h u)
    {Z : ℝ → ℝ} (highs : ∀ i ∈ S, h < Z i) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Cross (P i) (P j) C D (Z i) (Z j) c d := by
  have nz := sub_ne_zero.mpr ne
  obtain ⟨w,wp,q⟩ := safe_near z
  obtain ⟨i,ai,p,j,bj,n,lo,hi⟩ := cut_chord cf l nz m r (mul_pos wp (norm2_pos nz))
  have g := q _ (encircle nz p n lo hi)
  refine ⟨i,ai,j,bj,by rintro rfl; exact p.not_gt n,?_⟩
  rw [across_point] at p n
  apply high (highs _ ai) (highs _ bj) p (neg_pos.mpr n)
  simpa only [f,s,across,sub_eq_add_neg] using g

end
end Tame.Section

end
