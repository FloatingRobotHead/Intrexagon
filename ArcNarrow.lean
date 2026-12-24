module

public import ArcMoving
public import MarkerRatio

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Set Filter Topology

private theorem moving_coord (K : Knot) (u : ℝ)
    {L : ℕ → Space →L[ℝ] ℝ} {L₀ : Space →L[ℝ] ℝ} (cL : Tendsto L atTop (𝓝 L₀))
    (z : ℝ) :
    Tendsto (fun p : ℕ × ℝ => L p.1 (K.curve p.2 - K.curve u)) (atTop ×ˢ 𝓝 z)
      (𝓝 (L₀ (K.curve z - K.curve u))) := by
  have ev : Continuous (fun q : (Space →L[ℝ] ℝ) × Space => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (ev.tendsto _).comp ((cL.comp tendsto_fst).prodMk_nhds
    (((K.continuous.tendsto z).comp tendsto_snd).sub_const (K.curve u)))

theorem moving_unsigned {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d w u : ℝ}
    {r s t v : ℕ → ℝ} {r₀ s₀ t₀ v₀ : ℝ} {X₀ F₀ : Space →L[ℝ] ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀))
    (ct : Tendsto t atTop (𝓝 t₀)) (cv : Tendsto v atTop (𝓝 v₀))
    (fv : F₀ (K.curve v₀ - K.curve u) = 1) (xv : X₀ (K.curve v₀ - K.curve u) = 0)
    (ht : F₀ (K.curve t₀-K.curve u) < 1)
    (ok : ∀ z ∈ uIcc r₀ s₀, X₀ (K.curve z-K.curve u) = 0 →
      0 < F₀ (K.curve z-K.curve u) ∧ F₀ (K.curve z-K.curve u) < F₀ (K.curve t₀-K.curve u))
    (ends : ∀ i, Ends K H d w u (v i))
    (ord : ∀ i, Across w (r i) (s i) (t i) u (v i))
    {B : ℕ → ℝ} (small : Tendsto B atTop (𝓝 0))
    (narrow : ∀ i, Triangle.Narrow (K.curve u) (K.curve (t i)) (K.curve (s i))
      (K.curve (r i)) (K.curve (v i)) (B i)) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    (∀ᶠ i in atTop, X i (K.curve (s i)-K.curve u) ≠ 0) → Minor.HasCertificate K := by
  intro F X nonzero
  obtain ⟨cF,cX,axes⟩ := moving_axes (K := K) (u := u) cv fv xv
  choose D lt using narrow
  let a (i) := ((D i).v.2.1*(D i).d.2.2.1 - (D i).v.2.2.1*(D i).d.2.1)/(D i).d.2.1
  have ap (i) : 0 < a i := div_pos (sub_pos.mpr (D i).core.2.2.1) (D i).core.2.1.1
  have ca : Tendsto a atTop (𝓝 0) := squeeze_zero (fun i => (ap i).le)
    (fun i => ((div_lt_iff₀ (D i).core.2.1.1).mpr (lt i)).le) small
  let x (i : ℕ) (z : ℝ) : ℝ := X i (K.curve z - K.curve u)
  let f (i : ℕ) (z : ℝ) : ℝ := F i (K.curve z - K.curve u)
  let m (i : ℕ) : ℝ := (f i (t i) + a i * f i (s i)) / (1 + a i)
  have cT := (moving_coord K u cF t₀).comp (tendsto_id.prodMk ct)
  have cS := (moving_coord K u cF s₀).comp (tendsto_id.prodMk cs)
  have cm : Tendsto m atTop (𝓝 (F₀ (K.curve t₀ - K.curve u))) := by
    simpa only [m,f,F,Function.comp_def,id_eq,Pi.div_def,zero_mul,add_zero,div_one] using
      (cT.add (ca.mul cS)).div (ca.const_add 1) (by simp)
  have bound := late_contacts (x := x) (f := f) cr cs cm
    (moving_coord K u cX) (moving_coord K u cF) ok
  obtain ⟨i,contact,hm,⟨q,z⟩,off⟩ :=
    (bound.and ((cm.eventually_lt_const ht).and (axes.and nonzero))).exists
  let Y := -(x i (s i))⁻¹ • (X i).toLinearMap
  have ys : coord K Y u (s i) = -1 := by
    change -(x i (s i))⁻¹ * x i (s i) = -1
    rw [neg_mul,inv_mul_cancel₀ off]
  have yv : coord K Y u (v i) = 0 := by
    change -(x i (s i))⁻¹ * X i (K.curve (v i) - K.curve u) = 0
    rw [z,mul_zero]
  obtain ⟨g,h⟩ := (D i).transverse (X := Y) yv
  change (D i).d.2.1 * coord K Y u (r i) = -(_ * coord K Y u (s i)) at g
  change (D i).d.2.1 * coord K Y u (t i) = -(_ * coord K Y u (s i)) at h
  rw [ys,mul_neg_one,neg_neg] at g h
  have yp : 0 < coord K Y u (r i) := by
    apply pos_of_mul_pos_right _ (D i).core.2.1.1.le
    rw [g]
    exact (D i).core.2.1.2.1
  have yt : coord K Y u (t i) = a i :=
    (eq_div_iff (D i).core.2.1.1.ne').mpr ((mul_comm _ _).trans h)

  let R := (F i).toLinearMap - (m i - f i (s i)) • Y
  have axis (b) : coord K R u b = f i b - (m i - f i (s i)) * coord K Y u b := rfl
  refine replacement (K := K) (u := u) (v := v i) (r := r i) (s := s i) (t := t i)
    (m := m i) (X := Y) (F := R) (ends i) (ord i) ?_ yv yp
    (ys.trans_lt (by norm_num)) ((ap i).trans_eq yt.symm) hm ?_ ?_ ?_
  · rw [axis,yv,mul_zero,sub_zero]
    exact q
  · rw [axis,yt]
    have e : m i * (1 + a i) = f i (t i) + a i * f i (s i) :=
      div_mul_cancel₀ _ (ne_of_gt (add_pos one_pos (ap i)))
    linear_combination -e
  · rw [axis,ys,mul_neg_one,sub_neg_eq_add,add_sub_cancel]
  intro b hb eq
  rw [axis,eq,mul_zero,sub_zero]
  change -(x i (s i))⁻¹ * x i b = 0 at eq
  exact contact b hb ((mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr (inv_ne_zero off)))

end Tame.Arc

end
