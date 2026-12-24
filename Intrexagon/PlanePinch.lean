module

public import Intrexagon.MadeStrip
public import Intrexagon.LiftSections

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {h : Z ≃ₜ Z} {u v : Z} {ρ s : ℝ}

def Supported (h : Z ≃ₜ Z) (u : Z) (ρ : ℝ) := ∀ v, ρ ≤ dist v u → h v = v

theorem Supported.symm (o : Supported h u ρ) : Supported h.symm u ρ :=
  fun v x => h.symm_apply_eq.mpr (o _ x).symm

theorem Supported.stays (o : Supported h u ρ) (n : dist v u < ρ) : dist (h v) u < ρ := by
  by_contra! e
  rw [h.injective (o _ e)] at e
  exact n.not_ge e

theorem Supported.bound (o : Supported h u ρ) (pos : 0 < ρ) (v : Z) :
    dist (h v) v ≤ 2 * ρ := by
  rcases lt_or_ge (dist v u) ρ with a|a
  · exact (dist_triangle_right _ _ u).trans ((add_le_add (o.stays a).le a.le).trans_eq
      (two_mul _).symm)
  rw [o _ a,dist_self]
  positivity

def pinch (h : Z ≃ₜ Z) (u : Z) (s : ℝ) (v : Z) : Z :=
  if s = 0 then v else shrink u s (h (shrink u s⁻¹ v))

theorem pinch_one (h : Z ≃ₜ Z) (u v : Z) : pinch h u 1 v = h v := by
  simp [pinch,shrink_one]

theorem pinch_undo (h : Z ≃ₜ Z) (u : Z) (s : ℝ) (v : Z) :
    pinch h.symm u s (pinch h u s v) = v := by
  by_cases n : s = 0
  · simp [pinch,n]
  simp only [pinch,ite_eq_right n,shrink_inv _ _ n,Homeomorph.symm_apply_apply,shrink_other _ _ n]

theorem Supported.pinch_fixed (o : Supported h u ρ) (le : |s| ≤ 1) (d : ρ ≤ dist v u) :
    pinch h u s v = v := by
  by_cases n : s = 0
  · simp [pinch,n]
  have p : ρ ≤ dist (shrink u s⁻¹ v) u := by
    rw [shrink_rad,abs_inv]
    exact d.trans (le_mul_of_one_le_left dist_nonneg
      (one_le_inv₀ (abs_pos.mpr n) |>.mpr le))
  rw [pinch,ite_eq_right n,o _ p,shrink_other _ _ n]

theorem Supported.pinch_bound (o : Supported h u ρ) (pos : 0 < ρ) (v : Z) (s : ℝ) :
    dist (pinch h u s v) v ≤ |s| * (2 * ρ) := by
  by_cases n : s = 0
  · simp [pinch,n]
  have a := shrink_dist u (h (shrink u s⁻¹ v)) (shrink u s⁻¹ v) s
  rw [shrink_other _ _ n] at a
  rw [pinch,ite_eq_right n,a]
  exact mul_le_mul_of_nonneg_left (o.bound pos _) (abs_nonneg _)

def tube (h : Z ≃ₜ Z) (u : Z) (s : ℝ → ℝ) (x : Strip) : Strip :=
  (x.1,pinch h u (s x.1) x.2)

theorem tube_undo (h : Z ≃ₜ Z) (u : Z) (s : ℝ → ℝ) :
    Function.LeftInverse (tube h.symm u s) (tube h u s) :=
  fun _ => Prod.ext rfl (pinch_undo _ _ _ _)

theorem tube_approx (ap : PL.Made h) (u : Z) {s : ℝ → ℝ} (pos : ∀ t, 0 < s t)
    (c : Continuous s) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ (M : Strip → Strip) = tube h u s ∧
      (M.symm : Strip → Strip) = tube h.symm u s := by
  obtain ⟨H,w,k⟩ := shrink_approx u pos c
  have f (x : Strip) : H.symm x = (x.1,shrink u (s x.1)⁻¹ x.2) := by
    apply H.symm_apply_eq.mpr
    rw [k]
    exact Prod.ext rfl (shrink_other _ _ (pos _).ne').symm
  have t (g : Z ≃ₜ Z) (x : Strip) : H (onPlanes g (H.symm x)) = tube g u s x := by
    rw [f,k]
    change (x.1,shrink u (s x.1) (g (shrink u (s x.1)⁻¹ x.2))) = _
    rw [tube,pinch,ite_eq_right (pos _).ne']
  exact ⟨(H.symm.trans (onPlanes h)).trans H,(w.symm.trans (onPlanes_approx ap)).trans w,
    funext (t h),funext (t h.symm)⟩

theorem Supported.limit (o : Supported h u ρ) (pos : 0 < ρ) {a : ℕ → ℝ}
    (pa : ∀ n, 0 < a n) (ta : Tendsto a atTop (𝓝 0)) {s : ℝ → ℝ} (p : ∀ x, 0 ≤ s x) :
    TendstoUniformly (fun n => tube h u (fun t => max (s t) (a n))) (tube h u s) atTop := by
  have t : Tendsto (fun n => a n * (2*ρ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ta.mul_const (2*ρ)
  apply tendstoUniformly_iff.mpr
  intro ε pe
  filter_upwards [t.eventually (gt_mem_nhds (half_pos pe))] with n hn x
  change a n * (2*ρ) < ε/2 at hn
  rw [tube,tube,Prod.dist_eq,max_lt_iff,dist_self]
  refine ⟨pe,?_⟩
  change dist (pinch h u (s x.1) x.2) (pinch h u (max (s x.1) (a n)) x.2) < ε
  rcases le_total (a n) (s x.1) with m|m
  · rwa [max_eq_left m,dist_self]
  rw [max_eq_right m]
  have b := o.pinch_bound pos x.2 (s x.1)
  have c := o.pinch_bound pos x.2 (a n)
  rw [abs_of_nonneg (p _)] at b
  rw [abs_of_pos (pa n)] at c
  have d := b.trans (mul_le_mul_of_nonneg_right m (by positivity))
  exact (dist_triangle_right _ _ x.2).trans_lt
    ((add_lt_add (d.trans_lt hn) (c.trans_lt hn)).trans_eq (add_halves ε))

theorem Supported.taper (o : Supported h u ρ) (ap : PL.Made h) (pos : 0 < ρ)
    {s : ℝ → ℝ} (c : Continuous s) (p : ∀ x, 0 ≤ s x) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ (M : Strip → Strip) = tube h u s := by
  obtain ⟨a,_,m,t⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have pa : ∀ n, 0 < a n := fun n => (m n).1
  choose G g e r using fun n => tube_approx ap u
    (fun x => (pa n).trans_le (le_max_right (s x) _)) (c.max continuous_const)
  have f : TendstoUniformly (fun n => (G n : Strip → Strip)) (tube h u s) atTop := by
    simp only [e]
    exact o.limit pos pa t p
  have b : TendstoUniformly (fun n => ((G n).symm : Strip → Strip)) (tube h.symm u s) atTop := by
    simp only [r]
    exact o.symm.limit pos pa t p
  let M : Strip ≃ₜ Strip :=
    ⟨⟨tube h u s,tube h.symm u s,tube_undo _ _ _,tube_undo h.symm _ _⟩,
      f.continuous (Frequently.of_forall fun n => (G n).continuous),
      b.continuous (Frequently.of_forall fun n => (G n).symm.continuous)⟩
  have settled : PL.Settles G M := by
    intro D od b
    by_cases l : ∃ x ∈ D, 0 < s x.1
    · obtain ⟨x,hd,q⟩ := l
      let v := s x.1 / 2
      have vp : 0 < v := half_pos q
      refine ⟨D ∩ {y : Strip | v < s y.1},inter_subset_left,
        od.inter (isOpen_lt continuous_const (c.comp continuous_fst)),⟨x,hd,half_lt_self q⟩,?_⟩
      filter_upwards [t.eventually (gt_mem_nhds vp)] with n dn y hy
      change G n y = tube h u s y
      rw [e,tube,tube,max_eq_left ((show a n < v from dn).trans hy.2).le]
    push Not at l
    obtain ⟨x,dx,nx⟩ := off_column od b u
    let v := dist x.2 u / 2
    have vp : 0 < v := half_pos (dist_pos.mpr nx)
    have ta : Tendsto (fun n => a n * ρ) atTop (𝓝 0) := by simpa using t.mul_const ρ
    refine ⟨D ∩ {y : Strip | v < dist y.2 u},inter_subset_left,
      od.inter (isOpen_lt continuous_const (continuous_snd.dist continuous_const)),
      ⟨x,dx,half_lt_self (dist_pos.mpr nx)⟩,?_⟩
    filter_upwards [ta.eventually (gt_mem_nhds vp)] with n dn y hy
    have z : s y.1 = 0 := le_antisymm (l y hy.1) (p _)
    have w : ρ ≤ dist (shrink u (a n)⁻¹ y.2) u := by
      rw [shrink_rad,abs_inv,abs_of_pos (pa n),le_inv_mul_iff₀ (pa n)]
      exact ((show a n * ρ < v from dn).trans hy.2).le
    change G n y = tube h u s y
    rw [e,tube,tube,z,max_eq_right (pa n).le,pinch,pinch,ite_eq_right (pa n).ne',
      o _ w,shrink_other _ _ (pa n).ne',ite_eq_left rfl]
  exact ⟨M,PL.Made.uniform g settled f b,rfl⟩

end
end Tame.Tip

end
