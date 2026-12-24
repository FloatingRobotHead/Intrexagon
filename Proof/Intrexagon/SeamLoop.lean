module

public import Intrexagon.MatchedTame
public import CommonLoop

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Filter Metric Topology WeakSakuma WeakSakuma.Radial
noncomputable section

namespace PreservesRound
open WeakSakuma.Ambient
variable {G : Space ≃ₜ Space}

private theorem graph {w : Plane} {j : Plane → Space} (c : Continuous j)
    (z : ∀ y, (toR3 (j y)).2 = y) {D : Set Plane} (d : D ∈ 𝓝 w)
    (k : InjOn (fun y => (toR3 (G (j y))).2) D) : PreservesRound G := by
  obtain ⟨r,a,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp d
  let u (t : ℝ) := w + r • rim (t : T)
  have f : Continuous u := continuous_const.add
    ((rim_cont.comp (AddCircle.continuous_mk' (1:ℝ))).const_smul r)
  have s : Periodic u 1 := fun t =>
    congrArg (fun y => w + r • rim y) (AddCircle.coe_add_period (1:ℝ) t)
  have i : InjOn u (Ico 0 1) := by
    intro x a' y b' e
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (x := x) (y := y) (by simpa using a') (by simpa using b')).mp
      (rim_inj ((smul_right_inj a.ne').mp (add_left_cancel e)))
  have inside : MapsTo u (Ico 0 1) D := by
    intro t _
    apply m
    unfold u
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg a.le,rim_norm,mul_one]
  have loop (v : Plane → Space) (h : Continuous v) (g : InjOn (fun y => (toR3 (v y)).2) D) :
      IsUnknot (range (v ∘ u)) := by
    apply PairArc.projected_loop _ (h.comp f) (fun t => congrArg v (s t))
    intro x hx y hy e
    exact i hx hy (g (inside hx) (inside hy) (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)))
  apply of_common_loop (loop j c (fun x _ y _ e => (z x).symm.trans (e.trans (z y))))
  rw [← range_comp]
  exact loop (G ∘ j) (G.continuous.comp c) k

theorem of_plane {p : Space} (z : p 0 = 0)
    (h : ∀ᶠ x in 𝓝 p, x 0 = 0 → G x 0 = 0) : PreservesRound G := by
  let j (q : Plane) := toR3.symm (0,q)
  have c : Continuous j := toR3.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have b : j (toR3 p).2 = p := toR3.symm_apply_eq.mpr (Prod.ext z.symm rfl)
  have f := (c.tendsto (toR3 p).2).eventually (b.symm ▸ h :
    ∀ᶠ x in 𝓝 (j (toR3 p).2), x 0 = 0 → G x 0 = 0)
  apply graph c (fun _ => rfl) (show {q | G (j q) 0 = 0} ∈ 𝓝 (toR3 p).2 from f.mono fun _ i => i rfl)
  intro x a y b e
  have q := toR3.injective (Prod.ext ((show G (j x) 0 = 0 from a).trans
    (show G (j y) 0 = 0 from b).symm) e)
  exact congrArg Prod.snd (toR3.symm.injective (G.injective q))

theorem piecewise {P : Space ≃ₜ Space} {y : Space} (h : PL.Pieces P)
    (agree : G =ᶠ[𝓝 y] P) : PreservesRound G := by
  obtain ⟨r,pos,w⟩ := Metric.mem_nhds_iff.mp agree
  obtain ⟨a,D,sub,o,⟨p,m⟩,eq⟩ := Poly.Form.branch
    (show Poly.Form (closedBall y r) P from h _ (isCompact_closedBall _ _))
    P.continuous.continuousOn isOpen_ball ⟨_,mem_ball_self pos⟩ ball_subset_closedBall
  have i := Poly.affine_inj (P.injective.injOn.congr eq) (o.mem_nhds m)
  have l := a.linear_injective_iff.mpr i
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp l
    (toR3L.symm e₁)
  have n : toR3L v ≠ 0 := by
    intro t
    rw [toR3L.map_eq_zero_iff.mp t,map_zero] at hv
    have k := toR3L.symm.map_eq_zero_iff.mp hv.symm
    exact one_ne_zero (congrArg Prod.fst k)
  obtain ⟨L,b,t⟩ := pivot₁ n
  let j (u : Plane) := toR3L.symm (L (toR3L p) - L (0,u),u)
  have c : Continuous j := toR3L.symm.continuous.comp
    ((continuous_const.sub (L.continuous_of_finiteDimensional.comp
      (continuous_const.prodMk continuous_id))).prodMk continuous_id)
  have level (x : ℝ) (u : Plane) : L (x,u) = x + L (0,u) := by
    rw [show (x,u) = x • e₁ + (0,u) by simp [e₁],map_add,map_smul,b,smul_eq_mul,mul_one]
  have j0 : j (toR3L p).2 = p := by
    apply toR3L.injective
    unfold j
    rw [toR3L.apply_symm_apply]
    exact Prod.ext (sub_eq_of_eq_add (level _ _)) rfl
  have d : j ⁻¹' D ∈ 𝓝 (toR3L p).2 := c.continuousAt.preimage_mem_nhds (by rw [j0]; exact o.mem_nhds m)
  apply graph c (fun _ => rfl) d
  intro x hx y hy e
  let s := G (j x) 0 - G (j y) 0
  have diff : j x - j y = s • v := by
    apply l
    rw [map_smul,hv,show a.linear (j x - j y) = a (j x) - a (j y) from a.linear_apply_vsub _ _]
    have ax : G (j x) = a (j x) := (show G _ = _ from w (sub hx)).trans (eq hx)
    have ay : G (j y) = a (j y) := (show G _ = _ from w (sub hy)).trans (eq hy)
    change a (j x) - a (j y) = _
    rw [← ax,← ay]
    apply toR3L.injective
    rw [map_sub,map_smul,toR3L.apply_symm_apply]
    exact Prod.ext (mul_one s).symm (by rw [Prod.snd_sub,Prod.smul_snd]; change
      (toR3 (G (j x))).2 - (toR3 (G (j y))).2 = s • (0:Plane); rw [smul_zero]; exact sub_eq_zero.mpr e)
  have lz (u) : L (toR3L (j u)) = L (toR3L p) := by
    unfold j
    rw [toR3L.apply_symm_apply,level,sub_add_cancel]
  have q := congrArg (fun x => L (toR3L x)) diff
  simp only [map_sub,lz,sub_self,map_smul,smul_eq_mul] at q
  rw [(mul_eq_zero.mp q.symm).resolve_right t,zero_smul] at diff
  exact congrArg Prod.snd (toR3L.symm.injective (sub_eq_zero.mp diff))

end PreservesRound

theorem View.initial_plane {K : Knot} (c : ∀ t, View.BoxAt K t) :
    ∃ (H : Space ≃ₜ R3) (a b : ℝ) (F : Space ≃ₜ Space), PL.Made H ∧ View.Shell K H a b ∧
      PreservesRound F ∧ ∀ᶠ x in 𝓝 (K.curve b), x ∈ View.skin H ↔ F x 0 = 0 := by
  obtain ⟨G,a,b,m,i,j,k,_,s⟩ := c 0 1 one_pos
  have q : View.Shell K G a b := ⟨i.trans j,k,s⟩
  have z : (View.marks K a b).Finite := (finite_singleton _).insert _
  obtain ⟨r,h⟩ := z.isCompact.isBounded.subset_ball 0
  obtain ⟨P,E,u,v,_,fix,l⟩ :=
    q.adjust m isOpen_ball h (Q:=univ) univ_mem
  obtain ⟨y,far⟩ := NormedSpace.exists_lt_norm ℝ Space r
  let H := E.trans P
  let w := H (K.curve b)
  let A := (P.trans (Poly.straighten w)).trans toR3.symm
  have hA : PL.Pieces A := (PL.linear toR3L).symm.1.comp
    ((show PL.Pieces (Poly.straighten w) from fun _ _ =>
      (Poly.straighten_form w).1.mono (subset_univ _)).comp u.1 P.continuous)
    (P.trans (Poly.straighten w)).continuous
  refine ⟨H,a,b,E.trans A,v.trans u.made,l,?_,?_⟩
  · apply PreservesRound.piecewise (y := y) hA
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds far)] with x a
    exact congrArg A (fix (by simp only [mem_compl_iff,mem_ball,dist_zero_right]; exact a.not_gt))
  exact (H.continuous.tendsto _).eventually (Poly.straighten_at w)

end
end Tame

end
