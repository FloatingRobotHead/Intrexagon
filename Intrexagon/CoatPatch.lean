module

public import Intrexagon.CoatRadial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides Brown WeakSakuma
open scoped OnePoint
noncomputable section
variable {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {f : X → ℝ} {h : UnitShell (ℝ × P) → X}
    {u : UnitShell (ℝ × P)} {E : X ≃ₜ (ℝ × P)}

def Face (h : UnitShell (ℝ × P) → X) (E : X ≃ₜ (ℝ × P)) (u : UnitShell (ℝ × P)) :=
  ∀ᶠ v in 𝓝 u, v.val.1 = 1 ∧ E (h v) = (0,v.val.2)

theorem carried {J A : Layer f} {B : Layer (-f)} (k : IsClosed (skin f))
    (l : Full (add J A k) h) (p : 0 < J.d (h u))
    (formula : ∀ y t, E (J.J (y,t)) = ((E y).1+t,(E y).2))
    (m : Face h E u) :
    Patch (OnePoint.some ∘ span (add J A k) B h) := by
  let C := add J A k
  let L := span C B h
  let b := C.d (h u) / 2
  have pb := half_pos (l.pos u)
  let d (y : P) := max b (C.d (E.symm (0,y)))
  have cd : Continuous d := continuous_const.max
    (C.cd.comp (E.symm.continuous.comp (continuous_const.prodMk continuous_id)))
  have pd (y : P) : 0 < d y := lt_max_of_lt_left pb
  obtain ⟨H,g⟩ := to_radial cd pd
  let w := (u,mid)
  have lt : mid < (1:I) := show (1:ℝ)/2 < 1 from half_lt_self zero_lt_one
  have : (𝓝[>] mid).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,lt⟩
  suffices q : ∀ᶠ y in 𝓝 w, mid < y.2 →
      (E.trans H).onePointCongr (↑(L y)) = polar y by
    have c : Continuous (fun t : I => (u,t)) := continuous_const.prodMk continuous_id
    obtain ⟨s,l,r,a⟩ := ((eventually_lt_nhds lt).and
      ((c.tendsto mid).eventually q.eventually_nhds)).exists_gt
    refine ⟨(u,s),⟨lt_trans (half_pos zero_lt_one) l,r⟩,(E.trans H).onePointCongr,?_⟩
    exact ((continuous_snd.tendsto (u,s)).eventually (lt_mem_nhds l)).mp a
  let T (z : UnitShell (ℝ × P) × I) := 2*z.2.val-1
  have ct : Continuous T := (continuous_const.mul continuous_snd.subtype_val).sub continuous_const
  have ac : Continuous (fun z : UnitShell (ℝ × P) × I => C.d (h z.1)) :=
    C.cd.comp (l.c.comp continuous_fst)
  have jc : Continuous (fun z : UnitShell (ℝ × P) × I => J.d (h z.1)) :=
    J.cd.comp (l.c.comp continuous_fst)
  have k' : T w * C.d (h w.1) < J.d (h w.1) := by
    simpa [T,w,mid] using p
  have e : b < C.d (h w.1) := half_lt_self (l.pos _)
  have ce : Continuous (fun z : UnitShell (ℝ × P) × I => 2*(1-z.2.val)) :=
    continuous_const.mul (continuous_const.sub continuous_snd.subtype_val)
  filter_upwards [(continuous_fst.tendsto w).eventually m,
    (ce.tendsto w).eventually (lt_mem_nhds
      (show (1:ℝ)/2 < 2*(1-w.2.val) by norm_num [w,mid])),
    (ct.mul ac).continuousAt.eventually_lt jc.continuousAt k',
    (ac.tendsto w).eventually (lt_mem_nhds e)] with y a h1 sm big h0
  have t0 : 1 ≤ 2*y.2.val := ((div_lt_iff₀' zero_lt_two).mp h0).le
  have t1 : y.2.val < 1 := sub_pos.mp (pos_of_mul_pos_right
    (lt_trans (half_pos zero_lt_one) h1) zero_le_two)
  have dy : d y.1.val.2 = C.d (h y.1) := by
    unfold d
    rw [← a.2,E.symm_apply_apply,max_eq_right (le_of_lt big)]
  have band' : (h y.1,(2*y.2.val-1)*C.d (h y.1)) ∈ band f J.d :=
    ⟨l.zero _,mul_nonneg (sub_nonneg.mpr t0) (C.pos _),le_of_lt sm⟩
  change (↑(H (E (L y))) : OnePoint (ℝ × P)) = polar y
  unfold L
  rw [upper t0,cut]
  change (↑(H (E (stack J A _))) : OnePoint (ℝ × P)) = _
  rw [stack_left J A band',formula,a.2,Prod.fst,zero_add,Prod.snd,← dy,
    g _ _ t0 h1.le,polar_val t1]
  have uy : ((1:ℝ),y.1.val.2) = y.1.val := Prod.ext a.1.symm rfl
  rw [uy]

end
end Tame.Coat

end
