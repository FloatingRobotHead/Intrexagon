module

public import Intrexagon.RemoteFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t d h b x e y z a i q u : ℝ} {g : ℝ → ℝ}

theorem edge_pair (cg : Continuous g) (l : Left g b) (n : Left (-g) b) (hb : h < b) :
    ∃ q r, h < q ∧ q < r ∧ r < b ∧ g q = 0 ∧ g r = 0 ∧
      q ∈ pins g t ∧ r ∈ pins g t ∧ Plus g q ∧ Minus g r := by
  obtain ⟨a,⟨ha,ab⟩,pa⟩ := l h hb
  obtain ⟨i,⟨ai,ib⟩,ni⟩ := n a ab
  obtain ⟨j,⟨ij,jb⟩,pj⟩ := l i ib
  obtain ⟨q,⟨aq,qi⟩,qz,qp,plus⟩ := right_endpoint (t := t) cg ai pa (le_of_lt (by simpa using ni))
  obtain ⟨r,⟨ir,rj⟩,rz,rp,minus⟩ := right_endpoint (t := t) cg.neg ij ni
    (le_of_lt (by simpa using pj))
  exact ⟨q,r,ha.trans aq,qi.trans_lt ir,rj.trans_lt jb,qz,by simpa using rz,qp,
    by rwa [pins_neg] at rp,(plus),by simpa using minus⟩

theorem Remote.left (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (l : Left (signal J K p) b)
    (n : Left (-(signal J K p)) b) : Minor.HasCertificate K := by
  obtain ⟨q,r,hq,qr,rb,qz,rz,qp,rp,plus,minus⟩ := edge_pair (t := t)
    (continuous_signal J K p) l n v.hb
  have qb := qr.trans rb
  have dq := v.dh.trans hq
  obtain ⟨A,U,mr⟩ : ∃ A U, AtPlane J K p r A U :=
    ⟨_,_,site rz (v.front r ⟨dq.trans qr,rb⟩)⟩
  obtain ⟨C,V,mq⟩ : ∃ C V, AtPlane J K p q C V :=
    ⟨_,_,site qz (v.front q ⟨dq,qb⟩)⟩
  have ne := (v.clean.away v.faithful mr v.mid rp pin rb
    (by linarith only [dq,qr,v.pd,v.bp])).symm
  have nc := v.clean.away v.faithful mq v.mid qp pin qb (by linarith only [dq,v.pd,v.bp])
  obtain ⟨B,Q,H,D,th,td⟩ :=
    v.clean.unit_frame v.mid mr v.upper v.lower pin ne v.high.ne v.low.ne'
  have P := reframed mq (A-x)⁻¹ x
  have nc' : 0 ≠ change C (A-x)⁻¹ x := by
    simp [change,sub_ne_zero.mpr ne,sub_ne_zero.mpr nc.symm]
  apply Minor.HasCertificate.back
  have st : Stagger (signal J K.back (-p)) (backwards r) (backwards q) :=
    Or.inl ⟨back_order qr,back_minus minus,back_plus plus⟩
  exact gap (back_order rb) (back_order hq) (back_order v.dh)
    (back_lt_neg.mpr v.pd) (neg_lt_back_add.mpr v.bp) (back_on B) (back_plus l.plus)
    (back_on Q) (back_on P) st (back_on H) (back_on D)
    th.both.2.back td.both.2.back nc' v.high v.low

def Restricted (g : ℝ → ℝ) (d h b c : ℝ) :=
  Left g b ∧ Right (-g) b ∧ (∀ i ∈ Ioo b c, g i ≤ 0) ∧ (∀ i ∈ Ioo d h, 0 ≤ g i)

variable {c : ℝ}

theorem Remote.restricted (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (sw : Switch (signal J K p) b 1)
    (l : Left (signal J K p) b) (r : Right (-(signal J K p)) b)
    (cp : c ≤ p) (front : ∀ u ∈ Ioo b c, 0 < J.L (ray K p u))
    (absent : ¬ Minor.HasCertificate K) : Restricted (signal J K p) d h b c := by
  refine ⟨l,r,?_,?_⟩
  · rintro i ⟨bi,ic⟩
    exact le_of_not_gt fun gi => absent (v.after pin sw r bi (ic.trans_le cp)
      (fun u hu => front u ⟨hu.1,hu.2.trans ic⟩) gi)
  rintro i ⟨di,ih⟩
  exact le_of_not_gt fun gi => absent (v.before pin sw di ih gi)

theorem Remote.listed (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (both : b ∈ bothSet (signal J K p))
    (bc : b < c) (cp : c ≤ p) (front : ∀ u ∈ Ioo b c, 0 < J.L (ray K p u))
    (absent : ¬ Minor.HasCertificate K) :
    Restricted (signal J K p) d h b c ∨ Restricted (-(signal J K p)) d h b c := by
  rcases both_cases both with ⟨l,n⟩|⟨r,n⟩|⟨l,n⟩|⟨l,n⟩
  · exact (absent (v.left pin l n)).elim
  · obtain ⟨i,⟨bi,ic⟩,pos⟩ := r c bc
    exact (absent (v.after pin (Or.inl (right_osc r n)) n bi (ic.trans_le cp)
      (fun u hu => front u ⟨hu.1,hu.2.trans ic⟩) pos)).elim
  · exact Or.inl (v.restricted pin (switch_pos.mpr (Or.inr ⟨l,n⟩)) l n cp front absent)
  right
  rw [← opposite_signal]
  exact v.flip.restricted (pin_flip pin) (switch_pos.mpr (Or.inr (by
    rw [opposite_signal,neg_neg]; exact ⟨l,n⟩))) (by rwa [opposite_signal])
    (by rwa [opposite_signal,neg_neg]) cp front absent

end
end Tame.Level

end
