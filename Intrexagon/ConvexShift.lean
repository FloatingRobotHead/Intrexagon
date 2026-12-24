module

public import Intrexagon.PlanarSlide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {L U V : Set Z} {p : Z}

theorem nudge (k : IsCompact L) (hp : p ∈ L) (op : IsOpen U) (sub : L ⊆ U) :
    ∃ (H : Z ≃ₜ Z) (q : ℝ), PL.Made H ∧ 0 < q ∧ q < 1 ∧ EqOn H id Uᶜ ∧
       (∀ x, H x ∈ segment ℝ p x) ∧ ∀ x ∈ L, H x = p + q • (x-p) := by
  obtain ⟨d,hd,w⟩ := k.exists_thickening_subset_open op sub
  obtain ⟨B,hB,b⟩ := (k.isBounded.thickening (δ := d)).subset_closedBall_lt 0 p
  let r (x : Z) := max 0 (d - infDist x L)
  have lr : LipschitzWith 1 r := by
    apply LipschitzWith.const_max
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_left]
    exact (lipschitz_infDist_pt L).dist_le_mul x y
  have m (x) : r x ∈ Icc 0 d := ⟨le_max_left _ _,max_le hd.le (sub_le_self _ infDist_nonneg)⟩
  have near {x} (h : r x ≠ 0) : x ∈ thickening d L :=
    (mem_thickening_iff_infDist_lt ⟨p,hp⟩).mpr (sub_pos.mp
      ((lt_max_iff.mp ((m x).1.lt_of_ne h.symm)).resolve_left (lt_irrefl _)))
  have bound {x} (h : r x ≠ 0) : ‖p-x‖ ≤ B := (dist_eq_norm_sub' x p) ▸ mem_closedBall.mp (b (near h))
  let f (x) := r x • (p-x)
  have df (x y) : dist (f x) (f y) ≤ (B+d) * dist x y := by
    wlog le : r y ≤ r x generalizing x y
    · rw [dist_comm,dist_comm x]
      exact this y x (not_le.mp le).le
    by_cases h : r x = 0
    · have hy := le_antisymm (le.trans_eq h) (m y).1
      simp only [f,h,hy,zero_smul,dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
    apply (dist_triangle _ (r y • (p-x)) _).trans
    apply (add_le_add (dist_pair_smul _ _ _) (dist_smul_pair _ _ _)).trans
    rw [dist_zero_right,dist_zero_right,Real.norm_of_nonneg (m y).1,dist_sub_left,
      add_mul,mul_comm B]
    exact add_le_add (mul_le_mul (by simpa using lr.dist_le_mul x y) (bound h)
      (norm_nonneg _) dist_nonneg) (mul_le_mul_of_nonneg_right (m y).2 dist_nonneg)
  have t : 0 < 2 * (B+d) := by positivity
  obtain ⟨a,ha,u⟩ := exists_between (show 0 < 1 / (2 * (B+d)) by positivity)
  have small := (lt_div_iff₀ t).mp u
  have ad : a*d < 1 := by nlinarith
  let g := fun x => a • f x
  have c : Continuous g := (lr.continuous.smul (continuous_const.sub continuous_id)).const_smul a
  have bd (x) : ‖g x‖ ≤ a*(d*B) := by
    by_cases h : r x = 0
    · simp [g,f,h]; positivity
    rw [show g x = a • r x • (p-x) from rfl,norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (m x).1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (m x).2 (bound h) (norm_nonneg _) hd.le) ha.le
  have lip (x y) : 2 * dist (g x) (g y) ≤ dist x y := by
    unfold g
    rw [dist_smul₀,Real.norm_of_nonneg ha.le]
    calc
      _ ≤ 2 * (a * ((B+d) * dist x y)) := by
        gcongr; exact df x y
      _ = (a * (2 * (B+d))) * dist x y := by ring
      _ ≤ _ := mul_le_of_le_one_left dist_nonneg small.le
  obtain ⟨H,e,v⟩ := shift c bd lip
  refine ⟨H,1-a*d,e,sub_pos.mpr ad,sub_lt_self _ (by positivity),?_,?_,?_⟩
  · intro x u
    have h : r x = 0 := Classical.byContradiction fun t => u (w (near t))
    simp [v,g,f,h]
  · intro x
    rw [segment_symm ℝ p x,segment_eq_image',v]
    exact ⟨a * r x,⟨mul_nonneg ha.le (m x).1,(mul_le_mul_of_nonneg_left
      (m x).2 ha.le).trans ad.le⟩,by simp only [mul_smul,g,f]⟩
  intro x l
  have h : r x = d := by simp [r,infDist_zero_of_mem l,hd.le]
  simp only [v,g,f,h,sub_smul,one_smul,mul_smul,smul_sub]
  abel

theorem contract (k : IsCompact L) (cv : Convex ℝ L) (hp : p ∈ L) (op : IsOpen U)
    (sub : L ⊆ U) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ EqOn H id Uᶜ ∧ MapsTo H L V ∧
      ∀ N, Convex ℝ N → p ∈ N → MapsTo H N N := by
  obtain ⟨H,q,ap,pos,sm,e,m,g⟩ := nudge k hp op sub
  have fixed (n : ℕ) : ∃ G : Z ≃ₜ Z, PL.Made G ∧ EqOn G id Uᶜ ∧
      (∀ N, Convex ℝ N → p ∈ N → MapsTo G N N) ∧
      ∀ x ∈ L, G x = p + q^n • (x-p) := by
    induction n with
    | zero =>
      exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Z)).made,
        fun _ _ => rfl,fun _ _ _ _ y => y,fun x _ => by simp⟩
    | succ n ih =>
      obtain ⟨G,a,v,b,w⟩ := ih
      refine ⟨G.trans H,a.trans ap,fun _ u => (congrArg H (v u)).trans (e u),?_,?_⟩
      · exact fun N c z x y => c.segment_subset z (b N c z y) (m (G x))
      intro x l
      rw [Homeomorph.trans_apply,g _ (b L cv hp l),w x l,add_sub_cancel_left,smul_smul,pow_succ']
  obtain ⟨r,hr,d⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds pv)
  obtain ⟨B,b⟩ := k.isBounded.subset_closedBall p
  have t : Tendsto (fun n : ℕ => q^n*B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le sm).mul_const B
  obtain ⟨n,lt⟩ := (t.eventually (gt_mem_nhds hr)).exists
  obtain ⟨G,a,v,w,u⟩ := fixed n
  refine ⟨G,a,v,?_,w⟩
  intro x mx
  apply d
  rw [mem_ball,u x mx,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (pow_nonneg pos.le _),
    ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp (b mx))
    (pow_nonneg pos.le _)).trans_lt lt

end
end Tame.Engulf

end
