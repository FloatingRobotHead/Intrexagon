module

public import Tame.ColumnCriterion
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology
noncomputable section

def frameOp (A U W Z : Space) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj 0).smulRight (U-A) + (EuclideanSpace.proj 1).smulRight (W-A) +
    (EuclideanSpace.proj 2).smulRight (Z-A)

def coeff (A U W Z X : Space) : Coeff :=
  let v := (frameOp A U W Z).inverse (X-A)
  (-(v 0),v 2,v 1,v 0+v 2+v 1-1)

theorem coeff_normal (A U W Z X : Space) : Normal (coeff A U W Z X) := by
  simp only [Normal,coeff,neg_neg]
  ring

variable {A U W Z X : Space}

private theorem frame_invertible :
    Submodule.span ℝ {U-A,W-A,Z-A} = ⊤ ↔ (frameOp A U W Z).IsInvertible := by
  constructor
  · intro span
    have onto : Function.Surjective (frameOp A U W Z).toLinearMap := by
      intro x
      have h : x ∈ Submodule.span ℝ {U-A,W-A,Z-A} := by rw [span]; trivial
      obtain ⟨a,b,c,e⟩ := Submodule.mem_span_triple.mp h
      exact ⟨!₂[a,b,c],e⟩
    exact ⟨(LinearEquiv.ofBijective (frameOp A U W Z).toLinearMap
      ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩).toContinuousLinearEquiv,rfl⟩
  intro inv
  apply top_unique
  intro x _
  obtain ⟨v,rfl⟩ := inv.bijective.2 x
  exact Submodule.mem_span_triple.mpr ⟨v 0,v 1,v 2,rfl⟩

theorem point_sub (A U W Z : Space) {r : Coeff} (hn : Normal r) :
    point A U W Z r - A =
      (-r.1) • (U-A) + r.2.2.1 • (W-A) + r.2.1 • (Z-A) := by
  conv_lhs => rhs; rw [← one_smul ℝ A,← hn]
  unfold point
  module

theorem point_coeff (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤) :
    point A U W Z (coeff A U W Z X) = X := by
  let v := (frameOp A U W Z).inverse (X-A)
  have eq : v 0 • (U-A) + v 1 • (W-A) + v 2 • (Z-A) = X-A :=
    (frame_invertible.mp span).self_apply_inverse _
  have h := point_sub A U W Z (coeff_normal A U W Z X)
  simp only [coeff,neg_neg] at h
  exact sub_left_inj.mp (h.trans eq)

theorem coeff_unique {r : Coeff} (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hn : Normal r) (he : point A U W Z r = X) : coeff A U W Z X = r := by
  obtain ⟨u,z,w,a⟩ := r
  have hx : X-A = frameOp A U W Z !₂[-u,w,z] := by
    rw [← he]
    exact point_sub A U W Z hn
  simp only [coeff,hx,(frame_invertible.mp span).inverse_apply_self]
  change (- -u,z,w,-u+z+w-1) = _
  rw [neg_neg,show -u+z+w-1 = a from sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp hn)]

private theorem tendsto_frame {α : Type*} {L : Filter α} {A' U' W' Z' : α → Space}
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cw : Tendsto W' L (𝓝 W))
    (cz : Tendsto Z' L (𝓝 Z)) :
    Tendsto (fun x => frameOp (A' x) (U' x) (W' x) (Z' x)) L (𝓝 (frameOp A U W Z)) := by
  have h (i : Fin 3) := (ContinuousLinearMap.smulRightL ℝ Space Space (EuclideanSpace.proj i)).continuous
  exact (((h 0).tendsto _ |>.comp (cu.sub ca)).add ((h 1).tendsto _ |>.comp (cw.sub ca))).add
    ((h 2).tendsto _ |>.comp (cz.sub ca))

theorem tendsto_coeff {α : Type*} {L : Filter α} {A' U' V' W' Z' : α → Space}
    {V : Space} (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cw : Tendsto W' L (𝓝 W))
    (cz : Tendsto Z' L (𝓝 Z)) (cv : Tendsto V' L (𝓝 V)) :
    Tendsto (fun x => coeff (A' x) (U' x) (W' x) (Z' x) (V' x)) L (𝓝 (coeff A U W Z V)) := by
  have inv : ContinuousAt ContinuousLinearMap.inverse (frameOp A U W Z) := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    obtain ⟨e,h⟩ := frame_invertible.mp span
    rw [←h]
    exact NormedRing.inverse_continuousAt e.toUnit
  have app : Continuous fun p : (Space →L[ℝ] Space) × Space => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  have v := (app.tendsto _).comp ((inv.tendsto.comp (tendsto_frame ca cu cw cz)).prodMk_nhds (cv.sub ca))
  have coord (i : Fin 3) := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).tendsto _).comp v
  exact (coord 0).neg.prodMk_nhds ((coord 2).prodMk_nhds ((coord 1).prodMk_nhds
    ((((coord 0).add (coord 2)).add (coord 1)).sub_const 1)))

end
end Tame.Triangle

namespace Tame.Triangle
open Filter Topology
noncomputable section

variable {A U V W Z D : Space}

theorem value_of_point (H : Space →ₗ[ℝ] ℝ) (s : ℝ) {r : Coeff} (hn : Normal r) :
    H (point A U W Z r) - s = -r.1*(H U-s) + r.2.1*(H Z-s) +
      r.2.2.1*(H W-s) - r.2.2.2*(H A-s) := by
  simp only [point,map_add,map_sub,map_smul,smul_eq_mul]
  unfold Normal at hn
  linear_combination s * hn

variable {α : Type*} {L : Filter α} {A' U' V' W' Z' D' : α → Space}

theorem eventually_rows (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cv : Tendsto V' L (𝓝 V))
    (cw : Tendsto W' L (𝓝 W)) (cz : Tendsto Z' L (𝓝 Z)) (cd : Tendsto D' L (𝓝 D))
    {P : Coeff × Coeff → Prop}
    (near : ∀ᶠ p in 𝓝 (coeff A U W Z V,coeff A U W Z D), P p) :
    ∀ᶠ x in L, Submodule.span ℝ {U' x-A' x,W' x-A' x,Z' x-A' x} = ⊤ ∧
      P (coeff (A' x) (U' x) (W' x) (Z' x) (V' x),
        coeff (A' x) (U' x) (W' x) (Z' x) (D' x)) := by
  have frame := tendsto_frame ca cu cw cz
  have v := tendsto_coeff span ca cu cw cz cv
  have d := tendsto_coeff span ca cu cw cz cd
  exact ((frame.eventually (frame_invertible.mp span).eventually_nhds).mono
    (fun _ h => frame_invertible.mpr h)).and ((v.prodMk_nhds d).eventually near)

theorem triangle_resolution (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (good : markerReady (coeff A U W Z V) (coeff A U W Z D))
    (ca : Tendsto A' L (𝓝 A)) (cw : Tendsto W' L (𝓝 W))
    (H : Space →ₗ[ℝ] ℝ) (s : ℝ) (hz : H Z = s) (hd : H D = s) :
    ∀ᶠ x in L, (H (A' x) = s ∧ 0 < (H U-s)*(H (W' x)-s)) ∨
      (H (W' x) = s ∧ (H U-s)*(H (A' x)-s) < 0) →
        Minor.Certified ![A' x,U,V,W' x,Z,D] := by
  filter_upwards [eventually_rows span ca tendsto_const_nhds tendsto_const_nhds cw
    tendsto_const_nhds tendsto_const_nhds (ready_open.eventually_mem good)] with x h side
  obtain ⟨sp,ok⟩ := h
  have nd := coeff_normal (A' x) U (W' x) Z D
  refine coefficient_certificate sp (coeff_normal _ _ _ _ _) nd
    (direct_order ok ?_) (point_coeff sp).symm (point_coeff sp).symm
  have e := value_of_point (A := A' x) (U := U) (W := W' x) (Z := Z) H s nd
  rw [point_coeff sp,hz,hd,sub_self,mul_zero,add_zero] at e
  apply pos_of_mul_pos_left _ (sq_nonneg (H U-s))
  rcases side with ⟨ha,p⟩|⟨hw,p⟩
  · rw [ha,sub_self,mul_zero,sub_zero] at e
    exact (mul_pos ok.1.2.1.2.1 p).trans_eq (by linear_combination -(H U-s) * e)
  rw [hw,sub_self,mul_zero,add_zero] at e
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg ok.1.2.1.2.2 p)).trans_eq
    (by linear_combination -(H U-s) * e)

end
end Tame.Triangle

namespace Tame.Triangle
open Filter Topology
noncomputable section

structure Marker (E Q F G T : Space) where
  v : Coeff
  d : Coeff
  core : markerCore v d
  nv : Normal v
  nd : Normal d
  zv : v.1 = 0
  zd : d.1 = 0
  ev : point E E F G v = Q
  ed : point E E F G d = T

theorem point_base {E M F G : Space} {v : Coeff} (z : v.1 = 0) (N : Space) :
    point E M F G v = point E N F G v := by
  simp only [point,z,neg_zero,zero_smul]

theorem Marker.nominal {E M Q F G T : Space} (mk : Marker E Q F G T)
    (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤) :
    coeff E M F G Q = mk.v ∧ coeff E M F G T = mk.d :=
  ⟨coeff_unique span mk.nv ((point_base mk.zv E).trans mk.ev),
   coeff_unique span mk.nd ((point_base mk.zd E).trans mk.ed)⟩

def Narrow (E Q F G T : Space) (B : ℝ) : Prop :=
  ∃ m : Marker E Q F G T, m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1 < B*m.d.2.1

variable {E F G n U : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}

theorem frame_of_height (base : Submodule.span ℝ {n,F-E,G-E} = ⊤)
    (he : H E = s) (hf : H F = s) (hg : H G = s) (hu : H U ≠ s) :
    Submodule.span ℝ {U-E,F-E,G-E} = ⊤ := by
  have mem : U-E ∈ Submodule.span ℝ {n,F-E,G-E} := by rw [base]; exact Submodule.mem_top
  obtain ⟨c,b,d,e⟩ := Submodule.mem_span_triple.mp mem
  have hc : c ≠ 0 := by
    intro zero
    have h := congrArg H e
    simp [zero,he,hf,hg] at h
    exact hu (sub_eq_zero.mp (by simpa [eq_comm] using h))
  apply top_unique
  rw [← base]
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · apply Submodule.mem_span_triple.mpr
    refine ⟨c⁻¹,-(c⁻¹*b),-(c⁻¹*d),?_⟩
    rw [← e]
    calc
      _ = (c⁻¹*c) • x := by module
      _ = _ := by rw [inv_mul_cancel₀ hc,one_smul]
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ h)

end
end Tame.Triangle

end
