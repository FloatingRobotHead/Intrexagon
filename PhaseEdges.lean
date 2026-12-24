module
public import Foundations

@[expose] public section
namespace WeakSakuma.PhaseEdges
open Set Function Topology
noncomputable section

def inc (g : I → T) : ℝ := by
  classical
  exact if h : Continuous g then (real_lift g h).choose 1 - (real_lift g h).choose 0 else (0:ℝ)

theorem inc_of_lift {g : I → T} {a : I → ℝ} (ca : Continuous a)
    (eq : ∀ x, modOne (a x) = g x) : inc g = a 1 - a 0 := by
  have cg : Continuous g := (show modOne ∘ a = g from funext eq) ▸ modOne_cont.comp ca
  rw [inc,dif_pos cg]
  exact circle_lift_delta (real_lift g cg).choose_spec.1 ca
    (fun x => ((real_lift g cg).choose_spec.2 x).trans (eq x).symm)

theorem inc_mod {g : I → T} (cg : Continuous g) : modOne (inc g) = g 1 - g 0 := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  rw [inc_of_lift c e,show modOne (a 1 - a 0) = modOne (a 1) - modOne (a 0) from
    AddCircle.coe_sub _ _ _,e,e]

theorem inc_shift {g : I → T} (cg : Continuous g) (d : T) :
    inc (fun t => g t + d) = inc g := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective d
  have eq (t) : modOne (a t + r) = g t + d := by rw [modOne_add,e,show modOne r = d from hr]
  rw [inc_of_lift (c.add continuous_const) eq,inc_of_lift c e]
  simp only [Pi.add_apply]
  ring

theorem inc_rev {g : I → T} (cg : Continuous g) :
    inc (g ∘ unitInterval.symm) = -inc g := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  rw [inc_of_lift (g := g ∘ unitInterval.symm) (c.comp unitInterval.continuous_symm) (fun t => e _),inc_of_lift c e]
  simp

theorem inc_rect {g : I × I → T} (cg : Continuous g) :
    inc (fun t => g (t,0)) + inc (fun t => g (1,t)) =
      inc (fun t => g (0,t)) + inc (fun t => g (t,1)) := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  have hor (x : I) : inc (fun t => g (t,x)) = a (1,x) - a (0,x) :=
    inc_of_lift (c.comp (continuous_id.prodMk continuous_const)) (fun t => e (t,x))
  have ver (x : I) : inc (fun t => g (x,t)) = a (x,1) - a (x,0) :=
    inc_of_lift (c.comp (continuous_const.prodMk continuous_id)) (fun t => e (x,t))
  rw [hor,ver,ver,hor]
  ring

theorem circle_lift_transport (H : I × I → AddCircle (1 : ℝ)) (c : Continuous H)
    (e : ∀ s, H (s,1) = H (s,0)) {a : I → ℝ} {n : ℤ} (ca : Continuous a)
    (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = H (0,t)) (ea : a 1 = a 0 + n) :
    ∃ b : I → ℝ, Continuous b ∧ (∀ t, (b t : AddCircle (1 : ℝ)) = H (1,t)) ∧
      b 1 = b 0 + n := by
  obtain ⟨b,cb,hb⟩ := real_lift (fun t => H (1,t))
    (c.comp (continuous_const.prodMk continuous_id))
  have h := inc_rect c
  rw [funext e,add_comm (inc (fun t => H (0,t)))] at h
  have d := add_left_cancel h
  rw [inc_of_lift cb hb,inc_of_lift ca ha,ea,add_sub_cancel_left] at d
  exact ⟨b,cb,hb,sub_eq_iff_eq_add'.mp d⟩

def unit (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z,by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

def arg (z : ℂ) : T := if h : z ≠ 0 then angleMap.symm (unit z h) else 0

theorem arg_cont {X : Type} [TopologicalSpace X] {f : X → ℂ}
    (c : Continuous f) (ne : ∀ x, f x ≠ 0) : Continuous fun x => arg (f x) := by
  simp only [arg,dif_pos (ne _)]
  exact angleMap.symm.continuous.comp
    (((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (ne x)).smul c).subtype_mk _)

def turn : T := angleMap.symm (unit (-1) (by norm_num))

theorem turn_ne : turn ≠ 0 := by
  intro eq
  have h : (unit (-1) (by norm_num)) = angleMap 0 := (angleMap.apply_symm_apply _).symm.trans
    (congrArg angleMap eq)
  rw [angleMap,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero] at h
  have u := congrArg (fun x : Circle => (x : ℂ)) h
  norm_num [unit] at u

theorem arg_neg {z : ℂ} (hz : z ≠ 0) : arg (-z) = arg z + turn := by
  have neg : -z ≠ 0 := neg_ne_zero.mpr hz
  have add (x y : T) : angleMap (x+y) = angleMap x * angleMap y := by
    simp only [angleMap,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
  apply angleMap.injective
  simp only [arg,dif_pos hz,dif_pos neg,add,turn,angleMap.apply_symm_apply]
  apply Circle.ext
  change _ = ((unit z hz : Circle) : ℂ) * ((unit (-1) (by norm_num) : Circle) : ℂ)
  simp [unit]

end
end WeakSakuma.PhaseEdges
end
