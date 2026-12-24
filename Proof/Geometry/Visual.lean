module

public import Crossings
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame.Solid
open Direct Set Topology Filter Real EuclideanGeometry
noncomputable section

lemma strictCorner {Q V W P : Space} (F G : Space →ₗ[ℝ] ℝ)
    (fv : F V = F Q) (fp : F P = F Q) (fw : F W ≠ F Q)
    (gp : G P = G Q) (gv : G V ≠ G Q) :
    ∠ V Q P < ∠ V Q W + ∠ W Q P := by
  refine lt_of_le_of_ne (angle_le_angle_add_angle _ _ _ _) ?_
  have ne : W - Q ≠ 0 := sub_ne_zero.mpr (fun e => fw (congrArg F e))
  intro eq
  rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff (x:=V-Q) (z:=P-Q) ne).mp eq with h|h
  · obtain ⟨_,r,hr,e⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    have d := congrArg G e
    rw [map_sub,map_smul,map_sub,gp,sub_self,smul_eq_mul] at d
    exact (mul_ne_zero hr.ne (sub_ne_zero.mpr gv)) d.symm
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp h
  have d := congrArg F e
  simp [map_add,map_sub,NNReal.smul_def,fv,fp] at d
  exact fw (sub_eq_zero.mp d.symm)
def view (v : V6) (x : Space) :=
  ∠ (v 0) x (v 1) + ∠ (v 1) x (v 2) + ∠ (v 2) x (v 3) +
  ∠ (v 3) x (v 4) + ∠ (v 4) x (v 5) + ∠ (v 5) x (v 0)

lemma antipodes {A U V W Z D i q p j x : Space}
    (a : Sbtw ℝ A i U) (b : Sbtw ℝ U q V) (c : Sbtw ℝ W p Z) (d : Sbtw ℝ Z j D)
    (r : Sbtw ℝ i p q) (s : Sbtw ℝ p q j) (m : Sbtw ℝ p x q)
    (detour : ∠ V x p < ∠ V x W + ∠ W x p) :
    4*π < ∠ A x U + ∠ U x V + ∠ V x W + ∠ W x Z + ∠ Z x D + ∠ D x A := by
  have ixq := r.trans_right m
  have pxj := s.trans_left m
  have ixj := (r.trans_expand_left s).trans_right pxj
  have e := angle_add_angle_eq_pi_of_angle_eq_pi U ixq.angle₁₂₃_eq_pi
  have f := angle_add_angle_eq_pi_of_angle_eq_pi V m.angle₁₂₃_eq_pi
  have g := angle_add_angle_eq_pi_of_angle_eq_pi Z pxj.angle₁₂₃_eq_pi
  have h := angle_add_angle_eq_pi_of_angle_eq_pi A ixj.angle₁₂₃_eq_pi
  have t := angle_le_angle_add_angle x A D j
  rw [← angle_add_angle_eq_of_sbtw a,← angle_add_angle_eq_of_sbtw b,
    ← angle_add_angle_eq_of_sbtw c,← angle_add_angle_eq_of_sbtw d]
  simp only [angle_comm] at *
  linarith only [detour,e,f,g,h,t]

lemma nearView {v : V6} {x : Space} {H : Form} (u : Zigzag v H (H x))
    (b : 4*π < view v x) : ∀ᶠ y in 𝓝 x, 4*π < view v y := by
  have ne (i) : v i ≠ x := by
    intro e
    obtain ⟨j,k,l,m,n,o⟩ := u
    fin_cases i <;> norm_num at e <;> linarith [congrArg H e]
  have c (i j) : ContinuousAt (fun y => ∠ (v i) y (v j)) x :=
    (continuousAt_angle (x:=(v i,x,v j)) (ne i) (ne j)).comp (f:=fun y : Space => (v i,y,v j))
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
  have cv : ContinuousAt (view v) x :=
    (((((c 0 1).add (c 1 2)).add (c 2 3)).add (c 3 4)).add (c 4 5)).add (c 5 0)
  exact cv.eventually (lt_mem_nhds b)

lemma zeroOn {x y z : Space} (h : Sbtw ℝ x y z) {H : Form} {s : ℝ}
    (a : H x-s=0) (b : H z-s=0) : H y-s=0 := by
  obtain ⟨⟨t,_,rfl⟩,_⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module, ← show edge x z t = (1-t) • x + t • z by rfl,edgeH,a,b]
  ring

lemma sight {v : V6} (tr : TrefoilHexagon v) {i p q j x : Space}
    (ai : Sbtw ℝ (v 0) i (v 1)) (uq : Sbtw ℝ (v 1) q (v 2))
    (wp : Sbtw ℝ (v 3) p (v 4)) (zj : Sbtw ℝ (v 4) j (v 5))
    (ip : Sbtw ℝ i p q) (qj : Sbtw ℝ p q j) (mx : Sbtw ℝ p x q) :
    ∃ H : Form, Zigzag v H (H x) ∧ ∀ᶠ y in 𝓝 x, 4*π < view v y := by
  obtain ⟨F,s,A,U,V,W,Z,D⟩ := plane tr
  obtain ⟨G,t,w,z,d,a,u,b⟩ := plane (tr.rotate 3)
  norm_num at w z d a u b
  have fq := zeroOn uq U V
  have fp := zeroOn ip (zeroOn ai A U) fq
  have gp := zeroOn wp w z
  have gq := zeroOn qj gp (zeroOn zj z d)
  have fx := zeroOn mx fp fq
  have gx := zeroOn mx gp gq
  have z0 : Zigzag v (G-F) ((G-F) x) := by
    simp only [Zigzag,LinearMap.sub_apply]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  refine ⟨G-F,z0,nearView z0 ?_⟩
  exact antipodes ai uq wp zj ip qj mx
    (strictCorner F G (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))

lemma flipView (v : V6) (x : Space) : view (v ∘ flipSix) x = view v x := by
  norm_num [view,flipEq,Matrix.cons_val,angle_comm]; ring

lemma visual_region {v : V6} (tr : TrefoilHexagon v) :
    (interior {y | 4*π < view v y}).Nonempty := by
  have aux {w : V6} (r : TrefoilHexagon w) (c : FourCrossings w) :
      (interior {y | 4*π < view w y}).Nonempty := by
    obtain ⟨i,p,q,j,a,b,d,e,f,g⟩ := c
    obtain ⟨_,_,h⟩ := sight r a b d e f g (sbtw_midpoint_of_ne ℝ f.right_ne.symm)
    exact ⟨_,mem_interior_iff_mem_nhds.mpr h⟩
  rcases cross_or_flip tr with h|h
  · exact aux tr h
  simpa only [flipView] using aux (w:=v ∘ flipSix) (tr.reverse.rotate 4) h

lemma offCurve (K : Knot) {U : Set Space} (op : IsOpen U) (hu : U.Nonempty) :
    (interior (U \ range K.curve)).Nonempty := by
  have cl : IsClosed (range K.curve) := by
    rw [← K.periodic.image_Icc zero_lt_one 0]; exact (isCompact_Icc.image K.continuous).isClosed
  rw [(op.sdiff cl).interior_eq]
  by_contra empty
  have sub : U ⊆ range K.curve := fun x hx => by_contra fun hn => empty ⟨x,hx,hn⟩
  obtain ⟨x,nx,hx⟩ := (dense_compl_singleton (K.curve 0)).exists_mem_open op hu
  change x ≠ K.curve 0 at nx
  obtain ⟨p,rfl⟩ := sub hx
  obtain ⟨t,⟨l,h⟩,et⟩ := K.periodic.exists_mem_Ico₀ zero_lt_one p
  rw [et] at hx nx
  have e1 : K.curve 1 = K.curve 0 := by simpa using K.periodic 0
  obtain ⟨ε,ep,u⟩ := Metric.isOpen_iff.mp op _ hx
  obtain ⟨r,rp,b⟩ := exists_between (lt_min ep (dist_pos.mpr nx.symm))
  obtain ⟨er,dr⟩ := lt_min_iff.mp b
  let f (a : ℝ) := dist (K.curve a) (K.curve t)
  have cf : Continuous f := K.continuous.dist continuous_const
  have ft : f t = 0 := dist_self _
  obtain ⟨i,li,ei⟩ := intermediate_value_Icc' l cf.continuousOn
    (show r ∈ Icc (f t) (f 0) from ⟨ft.trans_le rp.le,dr.le⟩)
  obtain ⟨j,lj,ej⟩ := intermediate_value_Icc h.le cf.continuousOn
    (show r ∈ Icc (f t) (f 1) from ⟨ft.trans_le rp.le,by unfold f; rw [e1]; exact dr.le⟩)
  have dim : 1 < Module.rank ℝ Space := Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  have cover : Metric.sphere (K.curve t) r ⊆ K.curve '' Icc 0 t ∪ K.curve '' Icc t 1 := by
    rw [← image_union,Icc_union_Icc_eq_Icc l h.le,← zero_add (1:ℝ),K.periodic.image_Icc zero_lt_one 0]
    exact fun y hy => sub (u (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hy).trans_lt er)))
  obtain ⟨_,hs,⟨a,⟨la,at'⟩,rfl⟩,b,⟨tb,b1⟩,e⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_sphere dim _ _) _ _ (isCompact_Icc.image K.continuous).isClosed
      (isCompact_Icc.image K.continuous).isClosed cover
      ⟨_,Metric.mem_sphere.mpr ei,i,li,rfl⟩ ⟨_,Metric.mem_sphere.mpr ej,j,lj,rfl⟩
  have fa : f a = r := Metric.mem_sphere.mp hs
  rcases b1.eq_or_lt with rfl|hb
  · rw [← fa] at dr
    unfold f at dr; rw [← e,e1] at dr; exact lt_irrefl _ dr
  have ba : b = a := K.embedded ⟨l.trans tb,hb⟩ ⟨la,at'.trans_lt (tb.trans_lt hb)⟩ e
  have ta : t = a := le_antisymm (ba ▸ tb) at'
  exact rp.ne (ft.symm.trans ((congrArg f ta).trans fa))

def visualAngle (K : Knot) (y : Space) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (∑ i : Fin (n+3), ∠ (K.curve (t i)) y (K.curve (t (i+1))))

theorem visual_angle (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (x : Space) (r : ℝ), 0 < r ∧ ∀ y ∈ Metric.ball x r,
      y ∉ range K.curve ∧ ENNReal.ofReal (4*π) < visualAngle K y := by
  obtain ⟨t,o,m,tr⟩ := A K kn
  obtain ⟨x,h⟩ := offCurve K isOpen_interior (visual_region tr)
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨x,r,p,fun y hy => ⟨(b hy).2,?_⟩⟩
  have bound : ENNReal.ofReal (∑ i : Fin 6, ∠ (K.curve (t i)) y (K.curve (t (i+1)))) ≤
      visualAngle K y :=
    le_iSup_of_le 3 (le_iSup_of_le t (le_iSup_of_le o (le_iSup_of_le m le_rfl)))
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_) bound
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  simp only [← add_assoc]
  exact interior_subset (b hy).1
end
end Tame.Solid

end
