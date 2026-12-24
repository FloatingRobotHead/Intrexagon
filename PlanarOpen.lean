module
public import Foundations

@[expose] public section
namespace WeakSakuma
open Set Topology Metric Function
noncomputable section

namespace PlanarOpen

private abbrev Disk := ↥(closedBall (0 : ℝ × ℝ) 1)

private theorem bound (x : Disk) : ‖x.val‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using x.property

private theorem antipodes (a : Disk → ℝ) (ca : Continuous a) :
    ∃ x y : Disk, ‖x.val‖ = 1 ∧ y.val = -x.val ∧ a x = a y := by
  let q (t : I) : ℝ × ℝ := squareParam (t.val / 2)
  have cq : Continuous q :=
    squareParam_cont.comp (continuous_subtype_val.div_const _)
  have n (t : I) : ‖q t‖ = 1 := by
    have m : t.val / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.property.1 (by norm_num),by linarith [t.property.2]⟩
    simpa only [q,mem_sphere,dist_zero_right] using squareParam_mem m
  let x (t : I) : Disk := ⟨q t,by simp [mem_closedBall,n]⟩
  let y (t : I) : Disk := ⟨-q t,by simp [mem_closedBall,n]⟩
  have cx : Continuous x := cq.subtype_mk _
  have cy : Continuous y := cq.neg.subtype_mk _
  have rev : q 1 = -q 0 := by norm_num [q,squareParam]
  have ex : x 1 = y 0 := Subtype.ext rev
  have ey : y 1 = x 0 := Subtype.ext (show -q 1 = q 0 by rw [rev,neg_neg])
  obtain ⟨t,z⟩ : ∃ t, a (x t) = a (y t) := by
    rcases le_total (a (x 0)) (a (y 0)) with h|h
    · exact intermediate_value_univ₂ (a := 0) (b := 1) (ca.comp cx) (ca.comp cy) h
        (by simpa only [Function.comp_apply,ex,ey] using h)
    exact intermediate_value_univ₂ (a := 1) (b := 0) (ca.comp cx) (ca.comp cy)
      (by simpa only [Function.comp_apply,ex,ey] using h) h
  exact ⟨x t,y t,n t,rfl,z⟩

private theorem odd_zero (g : Disk → ℝ × ℝ) (cg : Continuous g)
    (odd : ∀ x y : Disk, ‖x.val‖ = 1 → y.val = -x.val → g y = -g x) :
    ∃ x, g x = 0 := by
  by_contra h
  have nz (x) : 0 < ‖g x‖ := norm_pos_iff.mpr (fun e => h ⟨x,e⟩)
  let u (x : Disk) := angle (g x) (nz x)
  have cu : Continuous u :=
    square.symm.continuous.comp (((cg.norm.inv₀ (fun x => (nz x).ne')).smul cg).subtype_mk _)
  have : ContractibleSpace Disk :=
    (convex_closedBall (0 : ℝ × ℝ) 1).contractibleSpace ⟨0,by simp⟩
  obtain ⟨a,ca,eq⟩ := real_lift u cu
  obtain ⟨x,y,n,opp,same⟩ := antipodes a ca
  have e := congrArg rim ((eq x).symm.trans ((congrArg modOne same).trans (eq y)))
  simp only [u,rim_angle,odd x y n opp,norm_neg,smul_neg] at e
  have w : (2:ℝ) • (‖g x‖⁻¹ • g x) = 0 := by rw [two_smul,eq_neg_iff_add_eq_zero.mp e]
  have z := (smul_eq_zero.mp w).resolve_left (by norm_num)
  exact (smul_ne_zero (inv_ne_zero (nz x).ne') (norm_pos_iff.mp (nz x))) z

private def weight (x : Disk) : ℝ := max 0 (2*‖x.val‖-1)

private theorem cw : Continuous weight :=
  continuous_const.max ((continuous_const.mul continuous_subtype_val.norm).sub continuous_const)

private theorem w0 (x : Disk) : 0 ≤ weight x := le_max_left _ _
private theorem w1 (x : Disk) : weight x ≤ 1 :=
  max_le zero_le_one (by linarith [bound x])

private def back (x : Disk) : Disk := ⟨-(weight x • x.val),by
  rw [mem_closedBall,dist_zero_right,norm_neg,norm_smul_of_nonneg (w0 x)]
  exact mul_le_one₀ (w1 x) (norm_nonneg _) (bound x)⟩

private theorem back_cont : Continuous back := (cw.smul continuous_subtype_val).neg.subtype_mk _

private def origin : Disk := ⟨0,by simp⟩

private theorem center (f : Disk → ℝ × ℝ) (cf : Continuous f) (i : Injective f) :
    range f ∈ 𝓝 (f origin) := by
  let A := {x : Disk | 1 ≤ 2*‖x.val‖}
  let d (x) := f x - f (back x)
  have cd : Continuous d := cf.sub (cf.comp back_cont)
  have compact : IsCompact A :=
    (isClosed_le continuous_const (continuous_const.mul continuous_subtype_val.norm)).isCompact
  have nonzero : (0 : ℝ × ℝ) ∉ d '' A := by
    rintro ⟨x,hx,z⟩
    have e : x = back x := i (sub_eq_zero.mp z)
    have b : x.val = -(weight x • x.val) := congrArg Subtype.val e
    have w : (1 + weight x) • x.val = 0 := by rw [add_smul,one_smul,eq_neg_iff_add_eq_zero.mp b]
    have y : x.val = 0 := (smul_eq_zero.mp w).resolve_left (by linarith [w0 x])
    change 1 ≤ 2*‖x.val‖ at hx
    norm_num [y] at hx
  obtain ⟨ε,pos,clear⟩ := Metric.mem_nhds_iff.mp
    ((compact.image cd).isClosed.isOpen_compl.mem_nhds nonzero)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨ε,pos,?_⟩
  intro q hq
  let g (x : Disk) := d x - (1-weight x) • (q-f origin)
  have cg : Continuous g := cd.sub ((continuous_const.sub cw).smul continuous_const)
  have rim_eq (x : Disk) (h : ‖x.val‖ = 1) : g x = d x := by norm_num [g,weight,h]
  have odd (x y : Disk) (hx : ‖x.val‖ = 1) (hy : y.val = -x.val) : g y = -g x := by
    have ny : ‖y.val‖ = 1 := by rw [hy,norm_neg,hx]
    have bx : back x = y := Subtype.ext (by norm_num [back,weight,hx,hy])
    have by' : back y = x := Subtype.ext (by norm_num [back,weight,hy,hx])
    rw [rim_eq x hx,rim_eq y ny]
    simp only [d,bx,by',neg_sub]
  obtain ⟨x,hx⟩ := odd_zero g cg odd
  have eq : d x = (1-weight x) • (q-f origin) := sub_eq_zero.mp hx
  by_cases b : x ∈ A
  · have small : d x ∈ ball (0 : ℝ × ℝ) ε := by
      rw [mem_ball,dist_zero_right,eq,norm_smul_of_nonneg (sub_nonneg.mpr (w1 x))]
      rw [mem_ball,dist_eq_norm] at hq
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (w0 x))) hq
    exact (clear small ⟨x,b,rfl⟩).elim
  have a : weight x = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge b))
  have k : back x = origin := Subtype.ext (by simp [back,origin,a])
  change f x - f (back x) = _ at eq
  rw [k,a,sub_zero,one_smul] at eq
  exact ⟨x,sub_left_inj.mp eq⟩

end PlanarOpen

theorem plane_interior {f : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : s ∈ 𝓝 p) (c : ContinuousOn f s) (inj : Set.InjOn f s) :
    f '' s ∈ 𝓝 (f p) := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let u (x : PlanarOpen.Disk) := p + r • x.val
  have cu : Continuous u := continuous_const.add (continuous_const_smul r |>.comp continuous_subtype_val)
  have m (x) : u x ∈ s := sub (by
    rw [mem_closedBall,dist_eq_norm,show u x = p + r • x.val from rfl,add_sub_cancel_left,
      norm_smul_of_nonneg pos.le]
    exact mul_le_of_le_one_right pos.le (PlanarOpen.bound x))
  have iu : Injective u := fun x y e => Subtype.ext
    (smul_right_injective _ pos.ne' (add_left_cancel (show p + r • x.val = p + r • y.val from e)))
  have t := PlanarOpen.center (f ∘ u) (c.comp_continuous cu m)
    (fun x y e => iu (inj (m x) (m y) e))
  rw [comp_apply,show u PlanarOpen.origin = p by simp [u,PlanarOpen.origin]] at t
  exact Filter.mem_of_superset t (by rintro _ ⟨x,rfl⟩; exact ⟨_,m x,rfl⟩)

open Filter

theorem plane_transfer {X : Type} [TopologicalSpace X] {z : X} {U : Set X} {j f : X → ℝ × ℝ}
    (ej : IsEmbedding j) (hu : j '' U ∈ 𝓝 (j z))
    (cf : Continuous f) (ij : InjOn f U) : f '' U ∈ 𝓝 (f z) := by
  let : Nonempty X := ⟨z⟩
  let g := f ∘ invFun j
  have hj (y) : g (j y) = f y := congrArg f (leftInverse_invFun ej.injective y)
  have cg : ContinuousOn g (j '' U) := by
    apply ej.isInducing.continuousOn_image_iff.mpr
    rw [show g ∘ j = f from funext hj]
    exact cf.continuousOn
  have ig : InjOn g (j '' U) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ k
    rw [hj,hj] at k
    exact congrArg j (ij ha hb k)
  have op := plane_interior hu cg ig
  rwa [hj,← image_comp,show g ∘ j = f from funext hj] at op

theorem plane_image {z : StandardDisk} {U : Set StandardDisk}
    (h : U ∈ 𝓝 z) (hz : ‖z.val‖ < 1) {f : StandardDisk → ℝ × ℝ}
    (cf : Continuous f) (ij : InjOn f U) : f '' U ∈ 𝓝 (f z) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let j : StandardDisk → ℝ × ℝ := e ∘ Subtype.val
  have ej : IsEmbedding j := e.isEmbedding.comp IsEmbedding.subtypeVal
  have hu : j '' U ∈ 𝓝 (j z) := by
    rw [show j = e ∘ Subtype.val from rfl,image_comp]
    apply e.isOpenMap.image_mem_nhds
    have h' : Subtype.val '' U ∈ map Subtype.val (𝓝 z) :=
      mem_map.mpr (mem_of_superset h (subset_preimage_image _ _))
    have m : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z.val :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball] using hz)) Metric.ball_subset_closedBall
    rwa [map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr m] at h'
  exact plane_transfer ej hu cf ij

end
end WeakSakuma
end
