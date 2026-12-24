module

public import Intrexagon.ConePersistence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support
open scoped NNReal
noncomputable section

def look (J : Camera) (a b : ℝ) : Camera :=
  ⟨J.L, J.X - (a/b) • J.Y, b⁻¹ • J.Y⟩

def shear (a b : ℝ) (z : Pt) : Pt := (z.1 - (a/b)*z.2,b⁻¹*z.2)
def unshear (a b : ℝ) (z : Pt) : Pt := (z.1+a*z.2,b*z.2)

variable {J : Camera} {K : Knot} {p i j a b : ℝ}

theorem shear_eq (a b : ℝ) :
    shear a b = ⇑((LinearMap.fst ℝ ℝ ℝ - (a/b) • LinearMap.snd ℝ ℝ ℝ).prod
      (b⁻¹ • LinearMap.snd ℝ ℝ ℝ)) := rfl

theorem undo (a : ℝ) (nz : b ≠ 0) : Function.LeftInverse (unshear a b) (shear a b) := by
  intro z
  simp [shear,unshear,div_eq_mul_inv,mul_assoc,mul_inv_cancel_left₀ nz]

theorem cont_shear (a b : ℝ) : Continuous (shear a b) := by
  rw [shear_eq]; exact LinearMap.continuous_of_finiteDimensional _

theorem proj_look (J : Camera) (K : Knot) (a b p i : ℝ) :
    proj (look J a b) K p i = shear a b (proj J K p i) := by
  ext <;> simp [look,shear,proj,alt,sub_apply,smul_apply] <;> ring

theorem orig (J : Camera) (K : Knot) (a p i : ℝ) (nz : b ≠ 0) :
    proj J K p i = unshear a b (proj (look J a b) K p i) := by
  rw [proj_look,undo a nz _]

theorem faithful_look (f : Faithful J) (a : ℝ) (nz : b ≠ 0) : Faithful (look J a b) := by
  intro z l x y
  simp only [look,sub_apply,smul_apply,smul_eq_mul] at x y
  have y0 := (mul_eq_zero.mp y).resolve_left (inv_ne_zero nz)
  exact f z l (by simpa only [y0,mul_zero,sub_zero] using x) y0

theorem missed (h : ¬ OrdinaryFull J K p i j) :
    ∃ a b : ℚ, (b:ℝ) ≠ 0 ∧ ¬ Fixed J K p i j ((a:ℝ),(b:ℝ)) := by
  by_contra! all
  apply h
  apply all_of_strict
  intro U nz
  have d : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨s,m,c⟩ := mem_closure_iff_seq_limit.mp (d U)
  refine fixed_limit tendsto_const_nhds tendsto_const_nhds c ?_
  filter_upwards [c.snd_nhds.eventually_ne nz] with n l
  obtain ⟨⟨a,b⟩,e⟩ := m n
  rw [← e] at l ⊢
  exact all a b l

theorem finite_slope (hi : front J K p i) (hj : front J K p j)
    (same : proj J K p i = proj J K p j) (nz : b ≠ 0) (bad : ¬ Fixed J K p i j (a,b)) :
    ∃ n : ℕ, ∀ᶠ w : Marks in 𝓝 (i,j), ConeBound (look J a b) K p n w.1 w.2 := by
  let R := look J a b
  let F := proj R K p
  have e : F i = F j := by unfold F R; rw [proj_look,proj_look,same]
  by_contra none
  have fail (n : ℕ) : ∃ w : Marks, dist w (i,j) < scale n ∧
      ((n:ℝ)+1) * |(F w.1).1 - (F w.2).1| < (F w.1).2 - (F w.2).2 := by
    by_contra! ok
    apply none
    refine ⟨n+1,?_⟩
    filter_upwards [Metric.ball_mem_nhds (i,j) (scale_pos n)] with w m
    unfold ConeBound
    rw [Nat.cast_add,Nat.cast_one]
    exact ok _ m
  choose w near lt using fail
  have c : Tendsto w atTop (𝓝 (i,j)) := Metric.tendsto_nhds.mpr fun δ d =>
    (scale_small.eventually (gt_mem_nhds d)).mono fun n z => (near n).trans z
  let X (n : ℕ) := (F (w n).1).1 - (F (w n).2).1
  let Y (n : ℕ) := (F (w n).1).2 - (F (w n).2).2
  have pos (n) : 0 < Y n := lt_of_le_of_lt (by positivity) (lt n)
  have u := ((show front R K p i from hi).near tendsto_const_nhds c.fst_nhds).2.2
  have v := ((show front R K p j from hj).near tendsto_const_nhds c.snd_nhds).2.2
  have cy : Tendsto Y atTop (𝓝 0) := by
    have t : Tendsto Y atTop (𝓝 ((F i).2-(F j).2)) := u.snd_nhds.sub v.snd_nhds
    rwa [e,sub_self] at t
  have cx : Tendsto (fun n => X n / Y n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) scale_small
    simp only [Function.comp_apply,abs_div,abs_of_pos (pos n),scale]
    apply le_of_lt
    rw [div_lt_div_iff₀ (pos n) (by positivity),one_mul,mul_comm]
    exact lt n
  have ca : Tendsto (fun n => X n / Y n + a) atTop (𝓝 a) := by simpa using cx.add_const a
  apply bad
  refine ⟨_,_,Y,_,c.fst_nhds,c.snd_nhds,cy,ca.prodMk_nhds tendsto_const_nhds,
    Eventually.of_forall fun n => ⟨pos n,?_⟩⟩
  have h : Y n * (X n / Y n) = X n := mul_div_cancel₀ _ (pos n).ne'
  rw [orig J K a p _ nz,orig J K a p (w n).2 nz]
  change unshear a b (F (w n).1) = unshear a b (F (w n).2) + Y n • (X n/Y n+a,b)
  ext
  · simp only [unshear,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_add,h]
    unfold X Y
    ring
  simp only [unshear,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  unfold Y
  ring

theorem rational_test (hi : front J K p i) (hj : front J K p j)
    (same : proj J K p i = proj J K p j) (weak : ¬ OrdinaryFull J K p i j) :
    ∃ (a b : ℚ) (n : ℕ), (b:ℝ) ≠ 0 ∧
      ∀ᶠ w : Marks in 𝓝 (i,j), ConeBound (look J a b) K p n w.1 w.2 := by
  obtain ⟨a,b,nz,bad⟩ := missed weak
  obtain ⟨n,test⟩ := finite_slope hi hj same nz bad
  exact ⟨a,b,n,nz,test⟩

end
end Tame.Graph

end
