module

public import Core
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Real EuclideanGeometry

noncomputable def interiorSix (A U V W Z D : Space) :=
  ∠ A U V + ∠ U V W + ∠ V W Z + ∠ W Z D + ∠ Z D A + ∠ D A U

namespace Direct
open Set
private lemma noMutual {A B C D E : Space} (dis : Disjoint (L A B) (L D E))
    (p : Hit A B C D E) (q : Hit C D E A B) : False := by
  obtain ⟨H,m,l,rh⟩ := edgeSep dis
  obtain ⟨y,hy,b⟩ := q
  obtain ⟨x,hx,a⟩ := p
  have u := low (H:=H) (t:=b)
  have v := low (H:=-H) (t:=flipT a)
  simp only [neg_apply,neg_lt_neg_iff] at v
  grind [start,finish]

lemma pairHit {v : V6} (tr : Knotted v) :
    Hit (v 0) (v 1) (v 2) (v 3) (v 4) ∨ Hit (v 2) (v 3) (v 4) (v 0) (v 1) := by
  have t := tr
  rcases piercedK t with p|p
  · exact Or.inl p
  rcases allPierced t 2 with q|q
  · rcases allPierced t 4 with r|r
    · exact (noMutual (t.edges 4 1 (by decide)) r p).elim
    exact (noMutual (t.edges 2 5 (by decide)) q r).elim
  exact Or.inr q

private lemma splitAngle {A B C p : Space} (h : p ∈ T A B C) (ne : p ≠ C) :
    ∠ A C B = ∠ A C p + ∠ p C B := by
  obtain ⟨a,b,c,ha,hb,_,n,rfl⟩ := h
  apply (InnerProductGeometry.angle_eq_angle_add_angle_iff (sub_ne_zero.mpr ne)).mpr
  right
  refine Submodule.mem_span_pair.mpr ⟨⟨a,ha⟩,⟨b,hb⟩,?_⟩
  change a • (A-C) + b • (B-C) = a • A + b • B + c • C - C
  rw [show c = 1-a-b by linarith]
  module

private lemma corner {v : V6} (tr : Knotted v) :
    ∠ (v 1) (v 2) (v 3) + ∠ (v 0) (v 2) (v 4) <
    ∠ (v 1) (v 2) (v 0) + ∠ (v 4) (v 2) (v 3) := by
  obtain ⟨H,s,A,B,C,D,_⟩ := planeK tr
  obtain ⟨F,r,fb,fc,fd,fe,_,fa⟩ := planeK (tr.rotate 1)
  obtain ⟨G,u,gc,gd,ge,_,_,gb⟩ := planeK (tr.rotate 2)
  have off {P Q p : Space} {K : Form} {w : ℝ} (l : p ∈ L P Q)
      (k : K p-w=0) (kp : K P-w ≠ 0) (fp : F P-r=0) (fq : F Q-r ≠ 0) :
      F p-r ≠ 0 ∧ p ∈ T Q P (v 2) := by
    obtain ⟨t,⟨lt,ut⟩,rfl⟩ := l
    refine ⟨?_,t,1-t,0,lt,sub_nonneg.mpr ut,le_rfl,by ring,by simp [edge,add_comm]⟩
    rw [edgeH,fp,mul_zero,zero_add]
    exact mul_ne_zero (by rintro rfl; rw [edge_zero] at k; contradiction) fq
  have m : ∃ p, F p-r ≠ 0 ∧ p ∈ T (v 0) (v 1) (v 2) ∧ p ∈ T (v 4) (v 3) (v 2) := by
    rcases pairHit tr with ⟨p,l,h⟩|⟨p,l,h⟩
    · obtain ⟨n,j⟩ := off l (flat A B C h) D.ne' fd fe.ne'
      exact ⟨p,n,h,j⟩
    rw [Lrev] at l
    obtain ⟨n,i⟩ := off l (flat gc gd ge h) gb.ne' fb fa.ne'
    obtain ⟨a,b,c,ha,hb,hc,z,e⟩ := h
    exact ⟨p,n,i,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩
  obtain ⟨p,ne,i,j⟩ := m
  norm_num at fb fc fd gc gd gb
  have np : p ≠ v 2 := by grind
  have hs : ∠ (v 1) (v 2) (v 3) < ∠ (v 1) (v 2) p + ∠ p (v 2) (v 3) := by
    refine (angle_le_angle_add_angle _ _ _ _).lt_of_ne fun eq => ?_
    rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff (sub_ne_zero.mpr np)).mp eq with h|h
    · obtain ⟨_,t,ht,e⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
      have d := congrArg G e
      simp [vsub_eq_sub,sub_eq_zero.mp gd,sub_eq_zero.mp gc,ht.ne] at d
      exact gb.ne' (sub_eq_zero.mp d)
    obtain ⟨_,_,e⟩ := Submodule.mem_span_pair.mp h
    have d := congrArg F e
    simp [vsub_eq_sub,NNReal.smul_def,sub_eq_zero.mp fb,sub_eq_zero.mp fc,sub_eq_zero.mp fd] at d
    exact ne d.symm
  have h := add_lt_add_of_lt_of_le hs (angle_le_angle_add_angle (v 2) (v 0) p (v 4))
  have a := splitAngle i np
  have b := splitAngle j np
  simp only [angle_comm] at *
  linarith only [a,b,h]

theorem knotted_angles {v : V6} (tr : Knotted v) :
    interiorSix (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) < 2*π := by
  have inj := vertices_distinct tr.1
  have t (i j k : Fin 6) (h : j ≠ i) := angle_add_angle_add_angle_eq_pi (v k) (inj.ne h)
  unfold interiorSix
  have e := corner (tr.rotate 2)
  have a := corner (tr.rotate 4)
  norm_num at e a
  linarith only [corner tr,e,a,t 0 1 2 (by decide),t 2 3 4 (by decide),
    t 4 5 0 (by decide),t 0 2 4 (by decide)]

theorem trefoil_angles {v : V6} (tr : TrefoilHexagon v) :
    interiorSix (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) < 2*π :=
  knotted_angles (knotted tr)
end Direct
end Tame

end
