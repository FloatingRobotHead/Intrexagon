module

public import Input
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame
open Set
noncomputable section
private def reverseParam (p : Fin 6 × EdgeTime) : Fin 6 × EdgeTime :=
  if h : p.2.val = 0 then (-p.1,p.2)
  else (-(p.1 + 1),⟨1 - p.2.val, sub_nonneg.mpr p.2.property.2.le,
    sub_lt_self _ (lt_of_le_of_ne p.2.property.1 (Ne.symm h))⟩)

theorem TrefoilHexagon.reverse {v : Fin 6 → Space} (h : TrefoilHexagon v) :
    TrefoilHexagon (fun i => v (-i)) := by
  have rev : Function.Involutive reverseParam := by
    rintro ⟨i,t⟩
    have nz : 1 - t.val ≠ 0 := (sub_pos.mpr t.property.2).ne'
    by_cases zero : t.val = 0 <;> simp [reverseParam,zero,nz]
  have e : polygonMap (fun i => v (-i)) = polygonMap v ∘ reverseParam := by
    funext ⟨i,t⟩
    by_cases zero : t.val = 0 <;> simp [reverseParam,zero,polygonMap,edge,add_comm]
  unfold TrefoilHexagon
  rw [e,rev.surjective.range_comp]
  exact ⟨h.1.comp rev.injective,h.2⟩
end
namespace Direct

lemma proper {v : V6} (tr : TrefoilHexagon v) {t a b c : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : a+b+c=1)
    (e : edge (v 3) (v 4) t = a • v 0 + b • v 1 + c • v 2) :
    0<a ∧ 0<c ∧ 0<t ∧ t<1 := by
  obtain ⟨H,s,A,B,C,D,E,_⟩ := plane tr
  have z := edgeH H s (v 3) (v 4) t
  rw [e,triH H s _ _ _ n,A,B,C] at z
  refine ⟨ha.lt_of_ne ?_,hc.lt_of_ne ?_,ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
  · rintro rfl
    apply distinctEdges (knotted tr) 3 1 (by decide) (by decide) (by decide) ⟨t,ht⟩ ⟨c,hc,by linarith⟩
    simpa [edge,show 1-c=b by linarith] using e
  · rintro rfl
    apply distinctEdges (knotted tr) 3 0 (by decide) (by decide) (by decide) ⟨t,ht⟩ ⟨b,hb,by linarith⟩
    simpa [edge,show 1-b=a by linarith] using e
  all_goals rintro rfl; linarith

private lemma extendCut {A B C p q : Space} {H : Form} {s a b c t : ℝ}
    (ab : A ≠ B) (pq : p ≠ q) (ha : 0 < a) (hc : 0 < c) (ht : 0 < t)
    (sum : a+b+c=1) (hp : p = a • A + b • B + c • C) (hq : q = edge B C t)
    (xs : 0 < H A-s) (ys : H B-s < 0) (zp : H p-s=0) (zq : H q-s=0) :
    ∃ i, Sbtw ℝ A i B ∧ Sbtw ℝ i p q := by
  let u := t*a
  let w := t*b-c*(1-t)
  have hu : 0 < u := mul_pos ht ha
  have hw : 0 < w := by
    rw [hp,triH H s _ _ _ sum] at zp
    rw [hq,edgeH] at zq
    apply pos_of_mul_pos_left _ (neg_nonneg.mpr ys.le)
    unfold w
    change 0 < (t*b-c*(1-t)) * -(H B-s)
    linarith only [mul_pos (mul_pos ht ha) xs,congrArg (t * ·) zp,congrArg (c * ·) zq]
  have h := add_pos hu hw
  have m : u+w+c = t := by unfold u w; linear_combination t*sum
  refine ⟨AffineMap.lineMap A B (w/(u+w)),sbtw_lineMap_iff.mpr
    ⟨ab,div_pos hw h,(div_lt_one h).mpr (by linarith)⟩,?_⟩
  refine sbtw_iff_right_ne_and_left_mem_image_Ioi.mpr
    ⟨pq.symm,t/(u+w),(one_lt_div h).mpr (by linarith),?_⟩
  apply smul_right_injective Space h.ne'
  simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul,mul_sub,mul_one,
    mul_div_cancel₀ _ h.ne',add_sub_cancel_right,show u+w-t = -c by linarith]
  rw [hp,hq]
  unfold edge u w
  module

private lemma opposite {v : V6} (tr : TrefoilHexagon v)
    (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    Hit (v 5) (v 4) (v 3) (v 2) (v 1) := by
  rcases (show Hit (v 3) (v 4) (v 5) (v 0) (v 1) ∨ Hit (v 3) (v 4) (v 5) (v 1) (v 2)
    from pierced (tr.rotate 3)) with h|h
  · obtain ⟨_,⟨t,ht,rfl⟩,i,j,k,hi,hj,hk,n,e⟩ := hit
    obtain ⟨ip,kp,_,_⟩ := proper tr ht hi hj hk n e
    obtain ⟨H,ne,W,Z,A⟩ := planeThrough (v 1) (v 3) (v 4) (v 0)
    let s := H (v 1)
    have U : H (v 1)-s = 0 := sub_self _
    have f := edgeH H s (v 3) (v 4) t
    rw [e,triH H s _ _ _ n,U,W,Z] at f
    have neg : H (v 2)-s ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith [mul_nonneg hi A] : k*(H (v 2)-s)≤0) kp
    obtain ⟨_,⟨r,hr,rfl⟩,a,b,c,ha,hb,hc,m,d⟩ := h
    obtain ⟨_,cp,_,rr⟩ := proper (tr.rotate 3) hr ha hb hc m d
    have g := edgeH H s (v 0) (v 1) r
    rw [d,triH H s _ _ _ m,U,W,Z] at g
    exact (noSplit (tr.rotate 1) ne U.le neg W.le Z.ge
      (show 0 ≤ H (v 5)-s from nonneg_of_mul_nonneg_right
        (by linarith [mul_nonneg (sub_nonneg.mpr rr.le) A] : 0 ≤ c*(H (v 5)-s)) cp) A).elim
  obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := h
  rw [Lrev] at l
  exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩

private lemma betweenEdge {A B : Space} {t : ℝ} (ne : A ≠ B) (l : 0<t) (r : t<1) :
    Sbtw ℝ A (edge A B t) B :=
  sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t,⟨l,r⟩,by rw [AffineMap.lineMap_apply_module,edge]⟩,ne⟩

def FourCrossings (v : V6) : Prop := ∃ i p q j : Space,
  Sbtw ℝ (v 0) i (v 1) ∧ Sbtw ℝ (v 1) q (v 2) ∧
  Sbtw ℝ (v 3) p (v 4) ∧ Sbtw ℝ (v 4) j (v 5) ∧
  Sbtw ℝ i p q ∧ Sbtw ℝ p q j

private lemma oriented {v : V6} (tr : TrefoilHexagon v)
    (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    FourCrossings v := by
  obtain ⟨q,⟨r,hr,rq⟩,d,e,f,hd,he,hf,m,eq⟩ := opposite tr hit
  obtain ⟨p,⟨t,ht,tp⟩,a,b,c,ha,hb,hc,n,ep⟩ := hit
  have inj := vertices_distinct tr.1
  have pq : p ≠ q := by
    rintro rfl
    apply distinctEdges (knotted tr) 3 1 (by decide) (by decide) (by decide)
      ⟨t,ht⟩ ⟨1-r,sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
    exact tp.trans (rq.symm.trans (by simp [edge,add_comm]))
  obtain ⟨ap,cp,tl,tu⟩ := proper tr ht ha hb hc n (tp.trans ep)
  obtain ⟨dp,fp,rl,ru⟩ := proper (tr.reverse.rotate 1) hr hd he hf m (rq.trans eq)
  obtain ⟨F,s,A,U,V,W,Z,D⟩ := plane tr
  obtain ⟨G,h,W',Z',D',A',U',V'⟩ := plane (tr.rotate 3)
  norm_num at W' Z'
  have px : F p-s=0 := flat A U V ⟨a,b,c,ha,hb,hc,n,ep⟩
  have qx : F q-s=0 := by rw [← rq,edgeH,V,U]; ring
  have py : G p-h=0 := by rw [← tp,edgeH,W',Z']; ring
  have qy : G q-h=0 := flat D' Z' W' ⟨d,e,f,hd,he,hf,m,eq⟩
  obtain ⟨i,ai,ip⟩ := extendCut (inj.ne (by decide)) pq ap cp (sub_pos.mpr ru) n ep
    (by rw [← rq,edge,edge,sub_sub_cancel,add_comm]) A' U' py qy
  obtain ⟨j,dj,qj⟩ := extendCut (inj.ne (by decide)) pq.symm dp fp (sub_pos.mpr tu) m eq
    (by rw [← tp,edge,edge,sub_sub_cancel,add_comm]) D Z qx px
  have qp : Sbtw ℝ (v 2) q (v 1) := by rw [← rq]; exact betweenEdge (inj.ne (by decide)) rl ru
  have pp : Sbtw ℝ (v 3) p (v 4) := by rw [← tp]; exact betweenEdge (inj.ne (by decide)) tl tu
  exact ⟨i,p,q,j,ai,qp.symm,pp,dj.symm,ip,qj.symm⟩

def flipSix (i : Fin 6) := -(i+4)
lemma flipEq : flipSix = ![2,1,0,5,4,3] := by funext i; fin_cases i <;> rfl
theorem cross_or_flip {v : V6} (tr : TrefoilHexagon v) :
    FourCrossings v ∨ FourCrossings (v ∘ flipSix) := by
  rcases pierced tr with hit|hit
  · exact Or.inl (oriented tr hit)
  right
  apply oriented (tr.reverse.rotate 4)
  change Hit (v 2) (v 1) (v 0) (v 5) (v 4)
  obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := hit
  rw [Lrev] at l
  exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩

end Direct
end Tame

end
