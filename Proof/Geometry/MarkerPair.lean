module

public import PlanarPentagon
public import MarkerBalance
public import MarkerRates
public import MarkerOrder
public import Tame.Realization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology
noncomputable section

private theorem first_rate {E M F G Q : Space} {H : Space →ₗ[ℝ] ℝ}
    {s e f g q r : ℝ} {v : Coeff}
    (ev : point E M F G v = Q) (nv : Normal v)
    (hm : s < H M) (he : H E - s = r*e) (hf : H F - s = r*f)
    (hg : H G - s = r*g) (hq : H Q - s = r*q) :
    v.1 = r/(H M-s) * (rate e f g v - q) := by
  have h := value_of_point (A := E) (U := M) (W := F) (Z := G) H s nv
  rw [ev,he,hf,hg,hq] at h
  rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hm).ne']
  unfold rate
  linear_combination h

def TestSigns (b : Bool) (h : ℝ → ℝ) (d : ℝ) (p : Fin 5 → ℝ) : Prop :=
  ((∃ᶠ s in 𝓝 (p 1), h s < d) ∧ Partner b h d (p 0) (p 2) (p 3) (p 4)) ∨
  Paired h d (p 0) (p 2) (p 3) (p 4)

theorem StrictAt.trefoil {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d m : ℝ} {p : Fin 5 → ℝ} {b : Bool}
    (pent : StrictAt (K.curve ∘ p) (K.curve m)) (ord : Inserted b m p)
    (plane : ∀ i, H (K.curve (p i)) = d) (above : d < H (K.curve m))
    (signs : TestSigns b (H ∘ K.curve) d p) : Minor.HasCertificate K := by
  obtain ⟨⟨mk⟩,span⟩ := pent
  let A (i : Fin 5) := Available (H ∘ K.curve) d (p i)
  obtain ⟨E,F,G,T,Q,aE,aF,aG,aT,aQ,zero,good,partner⟩ :
      ∃ E F G T Q, A 0 E ∧ A 2 F ∧ A 3 G ∧ A 4 T ∧ A 1 Q ∧
        rate E F G mk.d = T ∧
        0 < rate E F G mk.v - Q ∧
        Partner b (H ∘ K.curve) d (p 0) (p 2) (p 3) (p 4) := by
    rcases signs with ⟨nq,partner⟩ | pair
    · exact ⟨0,0,0,0,-1,Available.stay _,Available.stay _,Available.stay _,Available.stay _,
        Available.down nq,by simp [rate],by simp [rate],partner⟩
    obtain ⟨e,f,g,t,ae,af,ag,at',zero,good⟩ := pair.balance mk.core
    exact ⟨e,f,g,t,0,ae,af,ag,at',Available.stay _,zero,by rw [sub_zero]; exact good,pair.partner b⟩
  obtain ⟨E',F',G',T',ae,af,ag,at',near⟩ := rates_near partner
    mk.core aE aF aG aT zero good
  obtain ⟨eqv,eqd⟩ := mk.nominal span
  rw [← eqv,← eqd] at near
  have c (i : Fin 5) := (K.continuous.comp (continuous_apply i)).tendsto p
  have rows := eventually_rows span (c 0) tendsto_const_nhds (c 1) (c 2) (c 3) (c 4) near
  let z : Fin 5 → ℝ := ![E',Q,F',G',T']
  have avail : ∀ i, A i (z i) := by
    intro i
    fin_cases i
    · exact ae
    · exact aQ
    · exact af
    · exact ag
    · exact at'
  have cd : Continuous (fun u => H (K.curve u) - d) :=
    (H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const
  obtain ⟨r,hr,u,⟨order,sp,ok⟩,eq⟩ := Realization.realize_near (z := z) cd
    (fun i => sub_eq_zero.mpr (plane i)) avail (ord.stable.and rows)
  have nv := coeff_normal (K.curve (u 0)) (K.curve m) (K.curve (u 2)) (K.curve (u 3)) (K.curve (u 1))
  have nd := coeff_normal (K.curve (u 0)) (K.curve m) (K.curve (u 2)) (K.curve (u 3)) (K.curve (u 4))
  have ev := first_rate (point_coeff sp) nv above (eq 0) (eq 2) (eq 3) (eq 1)
  have ed := first_rate (point_coeff sp) nd above (eq 0) (eq 2) (eq 3) (eq 4)
  obtain ⟨pv,ord'⟩ := ok _ (div_pos hr (sub_pos.mpr above)) ev ed
  apply read_marker (K := K) order
  cases b
  · exact swap_trefoil sp (point_coeff sp).symm (point_coeff sp).symm nv nd pv.ne' ord'
  · exact coefficient_certificate sp nv nd ord' (point_coeff sp).symm (point_coeff sp).symm

end
end Tame.Triangle

end
