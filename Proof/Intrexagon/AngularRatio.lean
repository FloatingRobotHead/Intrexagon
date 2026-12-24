module

public import Intrexagon.AngularSides

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s : ℝ} {V : Set ℝ} {T : Pt}
  {U : Set Pt}
variable {m σ δ : ℝ} {q : ℝ}

theorem weight_pos (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    0 < (b/a*(1-b/a))*(b⁻¹-a⁻¹)/a := by
  have e : (b/a*(1-b/a))*(b⁻¹-a⁻¹)/a = ((a-b)/a^2)^2 := by
    field_simp
  rw [e]
  exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr ne) (pow_ne_zero 2 na))

def Weights (r M δ a b : ℝ) : Prop :=
  a ≠ 0 ∧ Ratio r M (b/a) ∧ 0 < (b/a*(1-b/a))*δ/a

theorem weights_near (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b),
      Weights (b/a) (|b/a|+1) (b⁻¹-a⁻¹) z.1 z.2 := by
  have x := continuous_fst.tendsto (a,b)
  have y := continuous_snd.tendsto (a,b)
  have u := y.div x na
  have p := u.const_sub 1
  have w : 1 - b/a ≠ 0 := sub_ne_zero.mpr (fun k => ne
    ((div_eq_one_iff_eq na).mp k.symm).symm)
  have h := ((u.mul p).mul_const (b⁻¹-a⁻¹)).div x na
  filter_upwards [x.eventually_ne na,(u.const_mul (b/a)).eventually
    (lt_mem_nhds (mul_self_pos.mpr (div_ne_zero nb na))),
    (p.const_mul (1-b/a)).eventually (lt_mem_nhds (mul_self_pos.mpr w)),
    u.abs.eventually (gt_mem_nhds (lt_add_one |b/a|)),h.eventually
    (lt_mem_nhds (weight_pos na nb ne))] with z k l r s f using ⟨k,⟨l,r,s⟩,f⟩

theorem factor_cont {X : Type} {l : Filter X} {f g : X → ℝ}
    (h : Tendsto f l (𝓝 p)) (k : Tendsto g l (𝓝 i)) (fi : front J K p i) (t : ℝ) :
    Tendsto (fun x => factor J K t (f x) (g x)) l (𝓝 (factor J K t p i)) :=
  (((depth_ct J K t).tendsto _).comp k).mul (fi.near h k).2.1

theorem ranges (fi : front J K p i) (fj : front J K p j)
    (ni : depth J K t i ≠ 0) (nj : depth J K t j ≠ 0)
    (ne : factor J K t p i ≠ factor J K t p j) :
    ∃ V ∈ 𝓝 p, ∃ S ∈ 𝓝 i, ∃ T ∈ 𝓝 j, ∀ q ∈ V, ∀ u ∈ S, ∀ v ∈ T,
      Weights (factor J K t p j / factor J K t p i)
        (|factor J K t p j / factor J K t p i|+1)
        (reciprocal J K t p j - reciprocal J K t p i)
        (factor J K t q u) (factor J K t q v) := by
  have x := continuous_fst.tendsto (p,i,j)
  have y := continuous_snd.tendsto (p,i,j)
  have z := (factor_cont x y.fst_nhds fi t).prodMk_nhds (factor_cont x y.snd_nhds fj t)
  obtain ⟨V,m,U,l,h⟩ := mem_nhds_prod_iff.mp (z.eventually
    (weights_near (mul_ne_zero ni fi.pos.ne') (mul_ne_zero nj fj.pos.ne') ne))
  obtain ⟨S,a,T,b,k⟩ := mem_nhds_prod_iff.mp l
  exact ⟨V,m,S,a,T,b,fun q d u e v f => h (show (q,u,v) ∈ V ×ˢ U from ⟨d,k ⟨e,f⟩⟩)⟩

open AffineMap

theorem scaled_line (n : a ≠ 0) :
    a*(z - lineMap x y (b/a)) = a*(z-x)-b*(y-x) := by
  rw [lineMap_apply_ring',add_comm _ x,sub_add_eq_sub_sub,mul_sub,
    ← mul_assoc a (b/a),mul_div_cancel₀ _ n]

theorem Weights.compare (h : Weights r m δ a b)
    (d : σ * (a*(z-x)-b*(y-x)) ≤ 0) :
    (b/a)*(1-b/a)*(δ*(σ*z) - lineMap (δ*(σ*x)) (δ*(σ*y)) (b/a)) ≤ 0 := by
  rw [← scaled_line h.1,mul_left_comm σ] at d
  have k := mul_nonpos_of_nonneg_of_nonpos h.2.2.le d
  rw [← mul_assoc,div_mul_cancel₀ _ h.1,mul_assoc] at k
  have e : δ*(σ*lineMap x y (b/a)) = lineMap (δ*(σ*x)) (δ*(σ*y)) (b/a) :=
    ((LinearMap.mul ℝ ℝ δ).comp (LinearMap.mul ℝ ℝ σ)).toAffineMap.apply_lineMap x y _
  rw [mul_sub σ,mul_sub δ,e] at k
  exact k

end
end Tame.Angle

end
