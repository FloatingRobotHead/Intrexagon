module

public import FlatLimitAxis
public import FlatLimitAvoid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

structure FlatGeometry (A : ScaleArray K L) (P U : Space) (u : Fin 6 → ℝ)
    (f : ℝ) (l : LineParam) (D X : Space →ₗ[ℝ] ℝ) : Prop where
  good : through K l ∉ rationalLines K
  line : ∀ B ∈ A.P, X (B-P) = 0 → B ∈ through K l
  first : K.curve (u 0) ∈ A.I
  rear : K.curve f ∈ A.J
  lift : f ∈ uIcc (u 2) (u 3)
  anchor : Straddles K A.P P (u 0)
  back : Straddles K A.P P f
  norm : D U = 1
  lateral : X U = 0
  non : ∃ C ∈ A.P, X (C-P) ≠ 0
  ax : X (K.curve (u 0)-P) = 0
  wx : X (K.curve f-P) = 0
  behind : D (K.curve f-P) < 0

private theorem short_rear {B U W : Space} {a : ℝ} {D : Space →ₗ[ℝ] ℝ}
    (d : D U = 1) (lt : 1 < a) (w : W ∈ axisLine B U)
    (clear : B + a • U ∉ segment ℝ (B+U) W) :
    D (W - (B + a • U)) < 0 := by
  obtain ⟨b,eq⟩ := Submodule.mem_span_singleton.mp w
  have e : W = B + b • U := by rw [eq,add_sub_cancel]
  rw [e] at clear ⊢
  simp only [add_sub_add_left_eq_sub,map_sub,map_smul,smul_eq_mul,d,mul_one,sub_neg]
  exact lt_of_not_ge fun ab => clear (axis_inside lt ab)

theorem Coherent.flat_geometry (c : Coherent A E rev P r v u)
    (ep : P ∈ endpoints K) (oi : P ∉ A.I) (oj : P ∉ A.J)
    (flat : transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p})
    {l : LineParam} (eq : through K l = axisLine r.A (longitudinal r.A r.W r.Z p))
    (away : through K l ∉ FlatLimit.exclusions K) (good : through K l ∉ rationalLines K) :
    ∃ f D X, FlatGeometry A P (longitudinal r.A r.W r.Z p) u f l D X := by
  let U := longitudinal r.A r.W r.Z p
  have fix : P = r.A + r.a • U := r.fixed_position c.fixed
  have pa : P ∈ axisLine r.A U := by
    change P - r.A ∈ Submodule.span ℝ {U}
    rw [fix,add_sub_cancel_left]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have ca := c.contacts.1
  have ai : r.A ∈ A.I := A.left_closed.mem_of_tendsto
    r.ca (Eventually.of_forall fun _ => c.anchors _)
  have hit : K.curve (u 0) ∈ A.I := ca.symm ▸ ai
  obtain ⟨f,mem,ef⟩ := c.rear.rear
  have fj : K.curve f ∈ A.J := ef.symm ▸ c.rear.inside c.rear.rear
  rw [eq] at away
  have sa := FlatLimit.straddles away ep A.pin.listed A.pin.left c.planeP oi hit pa
    (by rw [ca]; simp [axisLine])
  have w : r.W ∈ axisLine r.A U := (flat_axis flat).1
  have sf := FlatLimit.straddles away ep A.pin.listed A.pin.right c.planeP oj fj pa (ef.symm ▸ w)
  obtain ⟨D,d⟩ := Module.Projective.exists_dual_eq_one ℝ r.nonzero
  have hu : E.H U = 0 := by
    have h := E.diff (A.pin.left.on_plane ai) c.planeP
    rw [fix,add_sub_cancel_left,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (zero_lt_one.trans r.order.1).ne'
  obtain ⟨X,xu,non,ker⟩ := E.lateral c.planeP hu r.nonzero
  have line (Y) (y : Y ∈ A.P) (x : X (Y-P) = 0) : Y ∈ through K l := by
    rw [eq]
    change Y - r.A ∈ Submodule.span ℝ {U}
    rw [← sub_add_sub_cancel Y P r.A]
    exact Submodule.add_mem _ (ker _ (E.diff c.planeP y) x) pa
  have zero (Y) (y : Y ∈ axisLine r.A U) : X (Y-P) = 0 := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp y
    rw [fix,← sub_sub,← ha,map_sub,map_smul,map_smul,xu,smul_zero,smul_zero,sub_zero]
  refine ⟨f,D,X,good,line,hit,fj,mem,sa,sf,d,xu,non,zero _ (by rw [ca]; simp [axisLine]),
    zero _ (ef.symm ▸ w),?_⟩
  have blend : r.A + U ∈ segment ℝ r.W r.Z := by
    unfold U longitudinal
    rw [add_sub_cancel]
    exact ⟨1-p,p,(sub_pos.mpr c.hs).le,c.hp.le,sub_add_cancel _ _,rfl⟩
  rw [ef,fix]
  exact short_rear d r.order.1 w (fix ▸ c.rear.clear _ blend _ c.rear.rear)

end
end Tame.Ray.Box.Mixed.Sweep

end
