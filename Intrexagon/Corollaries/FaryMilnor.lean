module

public import Intrexagon.Corollaries.CertificateConsequences

@[expose] public section
namespace Tame.Curvature
open InnerProductGeometry Real Tame.Direct Tame.Triangle
noncomputable section
def turn6 (v : V6) : ℝ :=
  ∑ i : Fin 6, angle (v (i+1)-v i) (v (i+2)-v (i+1))

private theorem sideForms {v : V6} (cert : Minor.Certified v) (i : Fin 6) :
    ∃ F : Form, F (v (i+1)-v i)=0 ∧ F (v (i+2)-v (i+1))=0 ∧
      F (v (i+3)-v (i+2))≠0 := by
  let u := v (i+1)-v i
  let w := v (i+2)-v (i+1)
  let f : Bool → Space := fun b => if b then u else w
  let M := Submodule.span ℝ (Set.range f)
  have small : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have h := finrank_le_of_span_eq_top (R:=ℝ) (v:=f) e
    norm_num [Space,finrank_euclideanSpace] at h
  obtain ⟨F,nz,h⟩ := M.exists_le_ker_of_lt_top small
  have a : F u=0 := h (Submodule.subset_span ⟨true,rfl⟩)
  have b : F w=0 := h (Submodule.subset_span ⟨false,rfl⟩)
  refine ⟨F,a,b,?_⟩
  dsimp [u,w] at a b
  rw [map_sub] at a b ⊢
  have p := (cert.rotate i).plane_first F nz (F (v i)) (by simp)
    (by simpa [add_comm] using (sub_eq_zero.mp a))
    (by simpa [add_comm] using (show F (v (i+2))=F (v i) by linarith))
  simp only [add_comm (3:Fin 6) i] at p
  rcases p with ⟨q,_,_⟩|⟨q,_,_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem angles_model {v : V6} (cert : Minor.Certified v) {a u w z b c x y : ℝ}
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) : 4*π < turn6 v := by
  let d (i : Fin 6) := v (i+1)-v i
  let l := b+(b*u-a*c)
  let B := b+c
  let g := y*z-w*x+w
  let D := z+w
  let r := l • d 0 + B • d 1
  have lp : 0<l := add_pos hb hu
  have Bp : 0<B := add_pos hb hc
  have gp : 0<g := add_pos hr hw
  have Dp : 0<D := add_pos hz hw
  change -u+z+w-a=1 at nv
  change -c+x+y-b=1 at nd
  have ez : z=1+a+u-w := by linarith
  have ex : x=1+b+c-y := by linarith
  have eq1 : r = g • d 3 + D • d 4 := by
    change l • (v 1-v 0)+B • (v 2-v 1) = g • (v 4-v 3)+D • (v 5-v 4)
    rw [←ev,←ed]
    simp only [point,l,B,g,D]
    rw [ez]; try rw [ex]
    module
  have A : a • (-r) = ((b*u-a*c)*D) • d 1 + (l*D) • d 2 + (l*z) • d 3 := by
    change a • (-(l • (v 1-v 0)+B • (v 2-v 1))) =
      ((b*u-a*c)*D) • (v 2-v 1) + (l*D) • (v 3-v 2) + (l*z) • (v 4-v 3)
    rw [←ev]
    simp only [point,l,B,D]
    rw [ez]; try rw [ex]
    module
  have yp : 0<y := by
    have e : y*D=g+w*B := by dsimp [D,g,B]; rw [ex]; ring
    exact pos_of_mul_pos_left (e.symm ▸ add_pos gp (mul_pos hw Bp)) Dp.le
  have C : y • (-r) = (B*(y*z-w*x)) • d 4 + (g*B) • d 5 + (g*c) • d 0 := by
    rw [eq1]
    change y • (-(g • (v 4-v 3)+D • (v 5-v 4))) =
      (B*(y*z-w*x)) • (v 5-v 4) + (g*B) • (v 0-v 5) + (g*c) • (v 1-v 0)
    rw [←ed]
    simp only [point,g,B,D]
    rw [ez]; try rw [ex]
    module
  obtain ⟨F,f1,f2,f3⟩ := sideForms cert 1
  obtain ⟨G,g0,g1,g2⟩ := sideForms cert 0
  obtain ⟨J,j4,j5,j0⟩ := sideForms cert 4
  obtain ⟨M,m3,m4,m5⟩ := sideForms cert 3
  have dn (i : Fin 6) : d i≠0 := sub_ne_zero.mpr (fun h =>
    (show i+1 ≠ i by fin_cases i <;> decide) (vertices_distinct cert.trefoil.1 h))
  have h1 := roundChain (mul_pos hu Dp) (mul_pos lp Dp) (mul_pos lp hz) ha A F G f1 f2 f3 g1 g2 (dn 1)
  have h2 := roundChain (mul_pos Bp hr) (mul_pos gp Bp) (mul_pos gp hc) yp C J M j4 j5 j0 m4 m5 (dn 4)
  have rn : r ≠ 0 := by
    intro e
    have h := congrArg F A
    change F (a • (-r)) = F (_ • d 1 + _ • d 2 + _ • d 3) at h
    change F (d 1)=0 at f1
    change F (d 2)=0 at f2
    change F (d 3)≠0 at f3
    simp [e,map_add,map_smul,smul_eq_mul,f1,f2,lp.ne',hz.ne',f3] at h
  have t1 := splitAngle lp.le Bp.le zero_lt_one rn (show (1:ℝ) • r = _ by rw [one_smul])
  have t2 := splitAngle gp.le Dp.le zero_lt_one rn (show (1:ℝ) • r = _ by rw [one_smul]; exact eq1)
  unfold turn6
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.zero_eta,Fin.succ_zero_eq_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 4*π < angle (d 0) (d 1) + (angle (d 1) (d 2) + (angle (d 2) (d 3) + (angle (d 3) (d 4) + (angle (d 4) (d 5) + angle (d 5) (d 0)))))
  linarith only [h1,h2,t1,t2]
end
end Tame.Curvature

namespace Tame.Curvature
open Set Direct InnerProductGeometry
noncomputable section
theorem test_total_curvature {v : V6} (t : Minor.Test (Minor.ordinary v)) : 4*Real.pi < turn6 v := by
  obtain ⟨u,z,w,a,e,f,h,l,nv,nd,ev,ed,wt,hu⟩ := t.corollary_parameters
  obtain ⟨pu,pz,pw,pa,pe,pf,ph,pl,uf,zh,wl⟩ := wt
  exact angles_model (Or.inl t) nv nd ev.symm ed.symm pa pl pe pw pz hu (by nlinarith [zh])

theorem certificate_total_curvature {v : V6} (c : Minor.Certified v) : 4*Real.pi < turn6 v := by
  rcases c with t|t
  · exact test_total_curvature t
  have h := test_total_curvature t
  have eq : turn6 (Minor.shift v 1) = turn6 v := by
    simp [turn6,Minor.shift,Fin.sum_univ_succ] <;> ring
  rwa [eq] at h

/-- Exterior-angle sum of a cyclic polygon with at least three vertices. -/
def turning {n : ℕ} (v : Fin (n+3) → Space) : ℝ :=
  ∑ i, angle (v (i+1)-v i) (v (i+2)-v (i+1))

/-- Milnor total curvature as an extended nonnegative real, allowing infinity. -/
def totalCurvature (K : Knot) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (turning (K.curve ∘ t))


end
end Tame.Curvature
end
