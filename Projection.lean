module

public import Curvature

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Filter Topology Real InnerProductGeometry Direct
noncomputable section

def side (v : V6) (i : Fin 6) := v (i+1) - v i
private def turns (d : V6) := ∑ i, angle (d (i-1)) (d i)

def projectionOutgoing (v : V6) (i : Fin 6) :=
  if side v i = 0 then side v (i+1) else side v i

private lemma turn_bound {v : V6} (k : Knotted v) : 4*π < turns (side v) := by
  have eq : turns (side v) = turningSum v := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [side,sub_add_cancel,EuclideanGeometry.angle,vsub_eq_sub]
    rw [← neg_sub (v i) (v (i-1)),angle_neg_left,sub_sub_cancel]
  rw [eq]
  have a := knotted_angles k
  unfold turningSum
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  norm_num [Fin.reduceAdd,Fin.reduceSub,interiorSix] at a ⊢
  rw [show (-1 : Fin 6) = 5 by decide]
  linarith

private lemma transport {v : V6} (k : Knotted v) (F : Space →ₗ[ℝ] Space)
    (inj : Function.Injective F) : Knotted (F ∘ v) := by
  let G := (LinearEquiv.ofInjectiveEndo F inj).toContinuousLinearEquiv.toHomeomorph
  have e : polygonMap (F ∘ v) = F ∘ polygonMap v := by
    funext p; simp [polygonMap,edge]
  rw [Knotted,e,range_comp]
  refine ⟨inj.comp k.1,?_⟩
  rintro ⟨J,h⟩
  exact k.2 ⟨G.trans J,(image_comp J G _).trans h⟩

private lemma planar {v : V6} (k : Knotted v) (H : Form) (u : Space) (hu : H u = 1) :
    let P := (LinearMap.id : Space →ₗ[ℝ] Space) - H.smulRight u
    (∀ i, projectionOutgoing (P ∘ v) i ≠ 0) ∧ 4*π ≤ turns (projectionOutgoing (P ∘ v)) := by
  intro P
  have noPair (i : Fin 6) (a : P (side v i) = 0) (b : P (side v (i+1)) = 0) : False := by
    let z : V6 := fun j => v (j+i)
    have e : z 1 - z 0 = H (z 1 - z 0) • u := by
      simpa [z,add_comm,P,side,sub_eq_zero] using a
    have f : z 2 - z 1 = H (z 2 - z 1) • u := by
      simpa [z,P,side,sub_eq_zero,add_assoc,show (1:Fin 6)+1=2 by decide,
        add_comm (1:Fin 6) i,add_comm (2:Fin 6) i] using b
    obtain ⟨G,n,b,c,_⟩ := planeThrough (z 0) (z 0+u) (z 3) (z 4)
    rw [map_add,add_sub_cancel_left] at b
    have t := congrArg G e
    have s := congrArg G f
    simp only [map_sub,map_smul,b,smul_zero] at s t
    have ns (j : Fin 6) := noSplitK (v:=fun l => z (l+j)) ((k.rotate i).rotate j) (s:=G (z 0)) n
    norm_num [Fin.forall_fin_succ] at ns
    grind
  have pv (i) : side (P ∘ v) i = P (side v i) := by simp [side]
  have nz (i) : projectionOutgoing (P ∘ v) i ≠ 0 := by
    simp only [projectionOutgoing,pv]
    split <;> grind
  refine ⟨nz,?_⟩
  let w (r : ℝ) := v + r • side v
  let F (r : ℝ) := P + (r*r) • (LinearMap.id : Space →ₗ[ℝ] Space)
  have inj (r : ℝ) (hr : 0 < r) : Function.Injective (F r) := by
    intro x y e
    have t := congrArg H e
    simp [F,P,hu] at t
    have h : H x = H y := by simpa [hr.ne'] using t
    simp [F,P,h] at e
    have : (1+r*r) • x = (1+r*r) • y := by linear_combination (norm := module) e
    exact smul_right_injective Space (by positivity : 1+r*r ≠ 0) this
  let d (r : ℝ) (i : Fin 6) := if P (side v i) = 0 then r⁻¹ else 1
  let g (r : ℝ) (i : Fin 6) := d r i • side (F r ∘ w r) i
  have lim (i) : Tendsto (fun r => g r i) (𝓝[>] 0) (𝓝 (projectionOutgoing (P ∘ v) i)) := by
    let E := side v i
    let B := side v (i+1) - E
    have eq (r) : side (F r ∘ w r) i = P E + r • P B + (r*r) • (E + r • B) := by
      change F r _ - F r _ = _
      rw [← map_sub,show w r (i+1) - w r i = E + r • B by simp [w,B,E,side]; module]
      simp [F]
    simp only [projectionOutgoing,pv,g,d,eq]
    split
    · rename_i h
      have t : Tendsto (fun r : ℝ => P B + r • (E + r • B)) (𝓝[>] 0) (𝓝 (P B)) := by
        simpa using (show Continuous fun r : ℝ => P B + r • (E + r • B) by fun_prop
          ).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
      rw [show P B = P (side v (i+1)) by simp [B,E,h]] at t
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have ne : r ≠ 0 := (show 0 < r from hr).ne'
      simp [B,E,h,smul_add,← mul_smul,mul_assoc,ne]
    simpa [E] using (show Continuous fun r : ℝ => P E + r • P B + (r*r) • (E + r • B) by
      fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  let a := projectionOutgoing (P ∘ v)
  have lim' (i : Fin 6) : Tendsto (fun r => angle (g r (i-1)) (g r i))
      (𝓝[>] 0) (𝓝 (angle (a (i-1)) (a i))) := by
    have m := (continuousAt_angle (x:=(a (i-1),a i)) (nz (i-1)) (nz i)).tendsto.comp
      ((lim (i-1)).prodMk_nhds (lim i))
    exact m
  apply ge_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => lim' i))
  have cw : Tendsto w (𝓝[>] 0) (𝓝 v) := by
    simpa [w] using (show Continuous w by unfold w; fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  filter_upwards [cw.eventually k.stable,self_mem_nhdsWithin] with r kr hr
  have p (i) : 0 < d r i := by unfold d; split; exact inv_pos.mpr hr; exact one_pos
  apply (turn_bound (transport kr _ (inj r hr))).le.trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g
  rw [angle_smul_left_of_pos _ _ (p (i-1)),angle_smul_right_of_pos _ _ (p i)]

theorem fary_projection (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      ∀ (H : Form) (u : Space), H u = 1 →
        let P := (LinearMap.id : Space →ₗ[ℝ] Space) - H.smulRight u
        let d := projectionOutgoing (P ∘ K.curve ∘ t)
        (∀ i, d i ≠ 0) ∧ 4*π ≤ ∑ i, angle (d (i-1)) (d i) := by
  obtain ⟨t,o,m,tr⟩ := A K kn
  exact ⟨t,o,m,planar (knotted tr)⟩

end
end Tame

end
