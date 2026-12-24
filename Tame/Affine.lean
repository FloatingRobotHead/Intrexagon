module

public import Tame.Stability
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.AffineHexagon
open Matrix
open Set (Ico Ioi range)
noncomputable section
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev V := Fin 3 → ℝ
noncomputable def reflect (m : Bool) : M := diagonal ![1,1,if m then -1 else 1]
noncomputable def deformable (A : M) : Prop :=
  ∃ (m : Bool) (F : Time → M), Continuous F ∧ F 0=reflect m ∧ F 1=A ∧ ∀ t, (F t).det≠0

def xz (x z : ℝ) : M :=
  diagonal ![x,1,x] + z • !![0,0,-1; 0,0,0; 1,0,0]
def yz (y z : ℝ) : M :=
  diagonal ![1,y,y] + z • !![0,0,0; 0,0,-1; 0,1,0]

private theorem diag_path (d : V) (det : (diagonal d).det≠0) : deformable (diagonal d) := by
  have nz (i : Fin 3) : d i≠0 := by
    intro z; apply det; rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) z

  let k := d 2 / (d 0 * d 1)
  have kn : k ≠ 0 := div_ne_zero (nz _) (mul_ne_zero (nz _) (nz _))
  let m := decide (k<0)
  let a (i : Fin 3) (t : Time) := 1-(t:ℝ)+t*d i
  let z (t : Time) := (t:ℝ)*(1-t)
  let c (t : Time) := (1-(t:ℝ))*(if m then -1 else 1 : ℝ) + t*k
  let F (t : Time) : M := xz (a 0 t) (z t) * yz (a 1 t) (z t) * diagonal ![1,1,c t]
  have pair (t : Time) (i : Fin 3) : (a i t)^2 + (z t)^2 ≠ 0 := by
    intro e
    obtain ⟨u,v⟩ := sq_add_sq_eq_zero.mp e
    rcases mul_eq_zero.mp v with b|b
    · simp [a,b] at u
    · simp [a,(sub_eq_zero.mp b).symm,nz] at u
  refine ⟨m,F,?_,?_,?_,?_⟩
  · have ha (i) : Continuous (a i) := by unfold a; fun_prop
    have hz : Continuous z := by unfold z; fun_prop
    have hc : Continuous c := by unfold c; fun_prop
    have diag {u v w : Time → ℝ} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
        Continuous (fun t => diagonal (![u t,v t,w t] : V)) := by
      apply Continuous.matrix_diagonal
      apply continuous_pi
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      exact ⟨hu,hv,hw⟩
    exact (((diag (ha 0) continuous_const (ha 0)).add (hz.smul continuous_const)).mul
      ((diag continuous_const (ha 1) (ha 1)).add (hz.smul continuous_const))).mul
        (diag continuous_const continuous_const hc)
  · simp only [F,show z 0 = 0 by simp [z],xz,yz,zero_smul,add_zero,
      diagonal_mul_diagonal,reflect]
    apply congrArg Matrix.diagonal
    apply funext; simp [Fin.forall_fin_succ,a,c]
  · have h : c 1 = k := by simp [c]
    have e : d 0*d 1*k = d 2 := mul_div_cancel₀ _ (mul_ne_zero (nz _) (nz _))
    simp only [F,show z 1 = 0 by simp [z],xz,yz,zero_smul,add_zero,
      diagonal_mul_diagonal,h]
    apply congrArg Matrix.diagonal
    apply funext; simp [Fin.forall_fin_succ,a,e]
  intro t
  have cn : c t ≠ 0 := by
    have step (U : Set ℝ) (q : Convex ℝ U) (i : (if m then -1 else 1 : ℝ) ∈ U)
        (j : k ∈ U) : c t ∈ U :=
      q i j (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
    rcases lt_or_gt_of_ne kn with b|b
    · exact (Set.mem_Iio.mp (step _ (convex_Iio 0) (by simp [m,b]) b)).ne
    · exact (Set.mem_Ioi.mp (step _ (convex_Ioi 0) (by simp [m,b.not_gt]) b)).ne'
  have dx (x w : ℝ) : (xz x w).det = x^2+w^2 := by simp [xz,Matrix.det_fin_three,sq]
  have dy (x w : ℝ) : (yz x w).det = x^2+w^2 := by simp [yz,Matrix.det_fin_three,sq]
  simp only [F, det_mul,dx,dy,det_diagonal,Fin.prod_univ_three]
  simpa using mul_ne_zero (mul_ne_zero (pair t 0) (pair t 1)) cn

private theorem reflect_false : reflect false = 1 := by
  rw [reflect,← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  apply funext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨rfl,rfl,rfl⟩

private theorem reflect_sign (m n : Bool) (z : ℝ) :
    (if m then -1 else 1 : ℝ) * (if n then -z else z) =
      if xor m n then -z else z := by cases m <;> cases n <;> simp

private theorem reflect_mul (m n : Bool) : reflect m * reflect n = reflect (xor m n) := by
  rw [reflect,reflect,reflect,diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  apply funext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨one_mul (1:ℝ),one_mul (1:ℝ),reflect_sign m n 1⟩

private theorem matrix_path (A : M) (det : A.det≠0) : deformable A := by
  apply diagonal_transvection_induction_of_det_ne_zero deformable A det diag_path
  · intro s
    refine ⟨false,fun t => transvection s.i s.j ((t:ℝ)*s.c),?_,?_,by simp [TransvectionStruct.toMatrix],?_⟩
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      simp [transvection,Matrix.single]; split_ifs <;> fun_prop
    · simp [reflect_false]
    · intro t; rw [det_transvection_of_ne _ _ s.hij]; norm_num
  · rintro A B _ _ ⟨m,F,cf,f0,f1,fd⟩ ⟨n,G,cg,g0,g1,gd⟩
    refine ⟨xor m n,fun t => F t*G t,cf.mul cg,?_,by change F 1*G 1=_; rw [f1,g1],fun t => ?_⟩
    · change F 0*G 0=_; rw [f0,g0,reflect_mul]
    · change (F t*G t).det≠0; rw [det_mul]; exact mul_ne_zero (fd t) (gd t)

noncomputable def coord := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

noncomputable def mirrorPoint (m : Bool) (p : Space) : Space :=
  coord.symm (reflect m *ᵥ coord p)

noncomputable def mirrorHomeomorph (m : Bool) : Space ≃ₜ Space :=
  have inv : Function.Involutive (mirrorPoint m) := by
    intro x
    simp [mirrorPoint,mulVec_mulVec,reflect_mul,reflect_false]
  have c : Continuous (mirrorPoint m) :=
    coord.symm.continuous.comp (continuous_const.matrix_mulVec coord.continuous)
  ⟨⟨_,_,inv,inv⟩,c,c⟩

theorem mirror_torus (m n : Bool) :
    mirrorPoint m '' torusTrefoil n=torusTrefoil (xor m n) := by
  rw [torusTrefoil,←Set.range_comp,torusTrefoil]
  apply congrArg range; funext t
  apply PiLp.ext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  simp [reflect,mulVec_diagonal,coord,mirrorPoint,reflect_sign m n]

private theorem polygonMap_map (E : Space →ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    polygonMap (E ∘ v) = E ∘ polygonMap v := by
  funext q
  simp only [polygonMap,Function.comp_apply,edge,← AffineMap.lineMap_apply_module,E.apply_lineMap]

theorem affine_image_type (E : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∃ m, AmbientIsotopic (E '' range (polygonMap v)) (mirrorPoint m '' range (polygonMap v)) := by
  let L := (coord.symm.toLinearEquiv.trans E.linear).trans coord.toLinearEquiv
  let A : M := LinearMap.toMatrix' L.toLinearMap
  have act (p : V) : A *ᵥ p=L p := congrArg (fun f : V →ₗ[ℝ] V => f p) (Matrix.toLin'_toMatrix' L.toLinearMap)
  have inj : Function.Injective A.mulVec := by intro x y eq; exact L.injective ((act x).symm.trans (eq.trans (act y)))
  have det := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  obtain ⟨m,F,cf,start,stop,fd⟩ := matrix_path A (isUnit_iff_ne_zero.mp det)
  let lin (t : Time) := coord.symm.toLinearMap.comp ((F t).mulVecLin.comp coord.toLinearMap)
  let move (t : Time) : Space →ᵃ[ℝ] Space :=
    (AffineEquiv.vaddConst ℝ (t.val • E 0)).toAffineMap.comp (lin t).toAffineMap
  have first (x : Space) : move 0 x=mirrorPoint m x := by
    change coord.symm (F 0 *ᵥ coord x)+(0:ℝ) • E 0=_
    rw [start,zero_smul,add_zero]
    rfl
  have last (x : Space) : move 1 x=E x := by
    change coord.symm (F 1 *ᵥ coord x)+(1:ℝ) • E 0=E x
    rw [stop,act,one_smul]
    change coord.symm (coord (E.linear (coord.symm (coord x))))+E 0=E x
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    simpa using (E.map_vadd' (0:Space) x).symm
  have knots (t : Time) : Function.Injective (polygonMap (move t ∘ v)) := by
    rw [polygonMap_map]
    refine Function.Injective.comp ?_ emb
    intro x y eq
    apply coord.injective
    exact Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fd t)))
        (coord.symm.injective (show lin t x = lin t y from add_right_cancel eq))
  have con : Continuous (fun t : Time => move t ∘ v) := by
    apply continuous_pi; intro i
    change Continuous (fun t : Time => coord.symm (F t *ᵥ coord (v i))+t.val • E 0)
    apply Continuous.add _ (continuous_subtype_val.smul continuous_const)
    apply coord.symm.continuous.comp
    exact cf.matrix_mulVec continuous_const
  have motion := embedded_hexagon_path _ con knots
  rw [polygonMap_map,polygonMap_map,Set.range_comp,Set.range_comp,funext first,funext last] at motion
  exact ⟨m,motion.symm⟩

end
end Tame.AffineHexagon
namespace Tame
open Set
noncomputable section

theorem AmbientIsotopic.conjugate {S T : Set Space} (h : AmbientIsotopic S T)
    (e : Space ≃ₜ Space) : AmbientIsotopic (e '' S) (e '' T) := by
  obtain ⟨H, cf, ci, start, stop⟩ := h
  let J (t : Time) := (e.symm.trans (H t)).trans e
  refine ⟨J, e.continuous.comp (cf.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))),
    e.continuous.comp (ci.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))), ?_, ?_⟩
  · intro x
    change e (H _ (e.symm x)) = x
    rw [start, e.apply_symm_apply]
  · rw [← stop, image_image, image_image]
    apply image_congr
    intro x _
    change e (H _ (e.symm (e x))) = e (H _ x)
    rw [e.symm_apply_apply]

theorem polygonMap_affine (E : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    polygonMap (E ∘ v) = E ∘ polygonMap v :=
  AffineHexagon.polygonMap_map E.toAffineMap v

theorem affine_trefoil_polygon (E : Space ≃ᵃ[ℝ] Space) {v : Fin 6 → Space}
    (embedded : Function.Injective (polygonMap v)) {m : Bool}
    (type : AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)) :
    ∃ n, AmbientIsotopic (range (polygonMap (E ∘ v))) (torusTrefoil n) := by
  obtain ⟨n, imageType⟩ := AffineHexagon.affine_image_type E v embedded
  have reflected := type.conjugate (AffineHexagon.mirrorHomeomorph n)
  change AmbientIsotopic (AffineHexagon.mirrorPoint n '' range (polygonMap v))
    (AffineHexagon.mirrorPoint n '' torusTrefoil m) at reflected
  rw [AffineHexagon.mirror_torus] at reflected
  refine ⟨xor n m, ?_⟩
  rw [polygonMap_affine,range_comp]
  exact imageType.trans reflected

theorem TrefoilHexagon.affine {v : Fin 6 → Space} (h : TrefoilHexagon v)
    (E : Space ≃ᵃ[ℝ] Space) : TrefoilHexagon (E ∘ v) := by
  obtain ⟨emb,m,iso⟩ := h
  refine ⟨?_,affine_trefoil_polygon E emb iso⟩
  rw [polygonMap_affine]
  exact E.injective.comp emb
end
end Tame

end
