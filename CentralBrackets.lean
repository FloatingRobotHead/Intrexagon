module

public import ProjectedPath
public import FullSurround
public import GenericA

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions
open Set Ray Box TopologicalSpace
noncomputable section

theorem below {K : Knot} {A C : ℝ} {I : Set ℝ} (s : Surrounds K A C I)
    (H : Space →ₗ[ℝ] ℝ) (ne : H ≠ 0) (eq : H (K.curve C - K.curve A) = 0) :
    ∃ z ∈ I, H (K.curve z - K.curve A) < 0 := by
  let L := H.toContinuousLinearMap
  have nl : L ≠ 0 := fun e => ne (by ext x; exact DFunLike.congr_fun e x)
  have pn := norm_pos_iff.mpr nl
  have unity : ‖‖L‖⁻¹ • L‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pn),inv_mul_cancel₀ pn.ne']
  have h : L (K.curve C) = L (K.curve A) := sub_eq_zero.mp (by rw [← map_sub]; exact eq)
  obtain ⟨z,hz,lt⟩ := s _ unity (by simp only [ContinuousLinearMap.smul_apply,h])
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul] at lt
  refine ⟨z,hz,?_⟩
  rw [map_sub,sub_neg]
  exact lt_of_mul_lt_mul_left lt (inv_pos.mpr pn).le

theorem generic_A {K : Knot} {U V : Set ℝ}
    (oU : IsOpen U) (neU : U.Nonempty)
    (hit : ∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∃ A ∈ W, ∃ C ∈ Z, Surrounds K A C Z) :
    ∃ A ∈ U, ∀ Z ⊆ V, IsOpen Z → Z.Nonempty → ∀ H : Space →ₗ[ℝ] ℝ,
      H ≠ 0 → ¬ ∀ t ∈ Z, H (K.curve t - K.curve A) = 0 := by
  obtain ⟨B,ct,_,base⟩ := exists_countable_basis ℝ
  let J := {Z : Set ℝ | Z ∈ B ∧ Z ⊆ V ∧ Z.Nonempty}
  have cJ : J.Countable := ct.mono fun _ h => h.1
  letI : Countable J := cJ.to_subtype
  let P (i : J) (A : ℝ) := ∃ C ∈ i.val, Surrounds K A C i.val
  have op (i : J) : IsOpen {a : U | P i a} := by
    rw [isOpen_iff_mem_nhds]
    rintro a ⟨C,hc,h⟩
    have c : Continuous (fun a : U => (a.val,C)) := continuous_subtype_val.prodMk continuous_const
    exact Filter.mem_of_superset (c.continuousAt.preimage_mem_nhds ((open_surrounds K i).mem_nhds h))
      fun _ m => ⟨C,hc,m⟩
  obtain ⟨A,hA,g⟩ := common_time oU neU P op (fun i W wu ow nw =>
    hit W wu ow nw i i.property.2.1 (base.isOpen i.property.1) i.property.2.2)
  refine ⟨A,hA,?_⟩
  rintro Z sv oz ⟨z,hz⟩ H hn eq
  obtain ⟨T,ht,zt,tz⟩ := base.exists_subset_of_mem_open hz oz
  obtain ⟨C,hC,s⟩ := g ⟨T,ht,tz.trans sv,⟨z,zt⟩⟩
  obtain ⟨u,hu,lt⟩ := below s H hn (eq C (tz hC))
  exact lt.ne (eq u (tz hu))

private theorem unscale {a b : ℝ} {c x y : ℝ → ℝ}
    (pos : ∀ t ∈ Icc a b, 0 < c t)
    (br : Bracket (Icc a b) (fun s => c s * x s) (fun s => c s * y s)) :
    Bracket (Icc a b) x y := by
  obtain ⟨p,hp,q,hq,sign,neg,post⟩ := br
  have sub : uIcc p q ⊆ Icc a b := uIcc_subset_Icc hp hq
  exact ⟨p,hp,q,hq,fun t ht => pos_of_mul_pos_right (sign t ht) (pos t (sub ht)).le,
    neg_of_mul_neg_right neg (pos p hp).le, pos_of_mul_pos_right post (pos q hq).le⟩

theorem central_brackets {K : Knot} {A a b : ℝ} {V : Set ℝ}
    (oV : IsOpen V) (neV : V.Nonempty) (sub : V ⊆ Icc a b)
    (L : Space →ₗ[ℝ] ℝ) (hL : ∀ t ∈ Icc a b, L (K.curve A) < L (K.curve t))
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty → ∀ H : Space →ₗ[ℝ] ℝ,
      H ≠ 0 → ¬ ∀ t ∈ Z, H (K.curve t - K.curve A) = 0)
    (sur : ∀ C ∈ V, Surrounds K A C (Icc a b)) :
    ∃ C ∈ V, ∃ G H : Space →ₗ[ℝ] ℝ, G (K.curve C - K.curve A) = 0 ∧
      H (K.curve C - K.curve A) = 0 ∧ (∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0) ∧
      Bracket (Icc a b) (fun s => G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A)) ∧
      Bracket (Icc a b) (fun s => -G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A)) := by
  let v := fun t => K.curve t - K.curve A
  let c := fun t => (L (v t))⁻¹
  let f := fun t => c t • v t
  have pos (t) (ht : t ∈ Icc a b) : 0 < L (v t) := by
    simpa [v] using sub_pos.mpr (hL t ht)
  have pc (t) (ht : t ∈ Icc a b) : 0 < c t := inv_pos.mpr (pos t ht)
  have cv : Continuous v := K.continuous.sub continuous_const
  have cc : ContinuousOn c (Icc a b) :=
    (L.continuous_of_finiteDimensional.comp cv).continuousOn.inv₀ (fun t ht => (pos t ht).ne')
  have cf : ContinuousOn f (Icc a b) := cc.smul cv.continuousOn
  have norm (t) (ht : t ∈ Icc a b) : L (f t) = 1 := by
    simp only [f,c,map_smul,smul_eq_mul,inv_mul_cancel₀ (pos t ht).ne']
  have cancel (H : Space →ₗ[ℝ] ℝ) (t) (ht : t ∈ Icc a b) (eq : H (f t) = 0) :
      H (v t) = 0 := by
    rw [show f t = c t • v t from rfl,map_smul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pc t ht).ne'
  have good (Z) (hz : Z ⊆ V) (o : IsOpen Z) (n : Z.Nonempty) (H : Space →ₗ[ℝ] ℝ)
      (ne : H ≠ 0) : ¬ ∀ t ∈ Z, H (f t) = 0 := by
    intro flat
    exact gen Z hz o n H ne (fun t ht => cancel H t (sub (hz ht)) (flat t ht))
  have both (C) (hC : C ∈ V) (H : Space →ₗ[ℝ] ℝ) (ne : H ≠ 0) (eq : H (f C) = 0) :
      ∃ t ∈ Icc a b, H (f t) < 0 := by
    obtain ⟨t,ht,h⟩ := below (sur C hC) H ne (cancel H C (sub hC) eq)
    exact ⟨t,ht,by simpa only [f,map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg (pc t ht) h⟩
  obtain ⟨C,hC,G,H,hg,hh,lin,bp,bn⟩ := projected_path oV neV sub f cf L norm good both
  refine ⟨C,hC,G,H,cancel G C (sub hC) hg,cancel H C (sub hC) hh,lin,?_,?_⟩
  · apply unscale pc
    simpa only [f,v,map_smul,smul_eq_mul] using bp
  · apply unscale pc
    simpa only [f,v,map_smul,smul_eq_mul,mul_neg] using bn

end
end Tame.Directions

end
