module

public import Intrexagon.CamMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level.Pan
open Support Filter Topology Set Placed Minor
noncomputable section

variable {J : Camera} {K : Knot} {p d h b q e y z A U M Y t : ℝ}

theorem last_step (dh : d < h) (hq : h < q) (qb : q < b) (bp : b < p) (pd : p < d+1)
    (mb : AtPlane J K p b 0 z) (mq : AtPlane J K p q A U)
    (mh : AtPlane J K p h 0 y) (md : AtPlane J K p d t e)
    (plus : Plus (signal J K p) b) (sw : Switch (signal J K p) q 1)
    (pm : 0 < M) (py : 0 < Y)
    (test : Test (Gap.model A A (U-z) (U-z) (y-z) (z-e) M Y 1 0 t)) :
    Minor.HasCertificate K := by
  apply Minor.HasCertificate.back
  exact gap_realize (back_order qb) (back_order hq) (back_order dh) (back_lt_neg.mpr pd)
    (neg_lt_back_add.mpr bp) (back_on mb) (back_plus plus) (back_on mq) (back_on mq)
    (Or.inr ⟨rfl,back_switch sw⟩) (by simpa using back_on mh) (by simpa using back_on md) pm py test

theorem moving_gap (dh : d < h) (hq : h < q) (qb : q < b) (bp : b < p) (pd : p < d+1)
    (mb : AtPlane J K p b 0 z) (mq : AtPlane J K p q A U)
    (mh : Moves J K p h 0 y 1) (md : AtPlane J K p d 0 e)
    (plus : Plus (signal J K p) b) (sw : Switch (signal J K p) q 1)
    (toward : 0 < A) (ez : e < z) (zy : z < y)
    (shear : Plus (J.X ∘ ray K p) p)
    (flat : ∀ᶠ i in 𝓝 p, signal J K p i = 0) : Minor.HasCertificate K := by
  obtain ⟨w,small,⟨T⟩⟩ := mh.single
  obtain ⟨s,ss,eq⟩ := slopes small T.height zy
  obtain ⟨v,cv,cr,ok⟩ := viewers shear flat z ss
  let r i := J.L (ray K p (v i))
  have hi := sub_pos.mpr zy
  have lo := sub_pos.mpr ez
  obtain ⟨pz,cz⟩ := limits cr (tendsto_const_nhds (x := z))
  obtain ⟨py,cy⟩ := limits cr T.height
  obtain ⟨pe,ce⟩ := limits cr (tendsto_const_nhds (x := e))
  obtain ⟨pu,cu⟩ := limits cr (tendsto_const_nhds (x := U))
  have ca := lim_project z U A ss.1 cr
  have ct := lim_project z e 0 ss.1 cr
  have pt : ∀ᶠ i in atTop, 0 < project z (s i) (r i) e 0 := by
    filter_upwards [pe] with i live
    exact div_pos (by rw [zero_add]; exact mul_pos (ss.2 i) lo) live
  obtain ⟨M,g,pm,pg,test⟩ := Gap.limit (R := 1) (W := 0) (c := A) toward hi lo
    zero_le_one (add_zero _) (by simpa using toward) ca ca (cu.sub cz) (cu.sub cz)
    (cy.sub cz) (cz.sub ce) ct pt
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,pt,pz,py,pe,pu,ok,eq,T.time.eventually (lt_mem_nhds dh),
    T.time.eventually (gt_mem_nhds hq),cv.eventually (lt_mem_nhds bp),
    cv.eventually (gt_mem_nhds pd)] with i check small' lz ly le lu o ee di iq bv vd
  have hs : J.X (ray K p (v i)) = s i*(1-z*r i) := o.2
  have sig := unchanged o.1 z (s i)
  have ti : AtPlane J K p (T.u i) (w i) (T.h i) := by
    simpa only [zero_add,one_mul] using T.mark i
  exact last_step di iq qb bv vd (centered o.1 hs rfl mb lz)
    (adjust o.1 hs rfl mq lu) (higher o.1 hs rfl ti ly ee) (adjust o.1 hs rfl md le)
    (by rwa [sig]) (by rwa [sig]) pm (mul_pos pg small') check

end
end Tame.Level.Pan

end
