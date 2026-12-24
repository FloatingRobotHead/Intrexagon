module

public import Intrexagon.AngularLens

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a c d i j k y u v w r s : ℝ} {D : Set ℝ} {T : Pt}
open Graph
variable {g : ℝ → ℝ} {σ m : ℝ}

theorem signed_match {q : ℝ} (fq : depth J K t q < 0)
    (fu : front J K q u) (fv : front J K q v) (fp : front J K p u)
    (nu : depth J K t u ≠ 0) (nv : depth J K t v ≠ 0)
    (mu : proj J K t q = ((proj J K t u).1,g (proj J K t u).1))
    (mv : proj J K t v = ((proj J K t u).1,g (proj J K t u).1))
    (e : σ * ((proj J K q u).2 - (proj J K q v).2) ≤ m * |(proj J K q u).1 - (proj J K q v).1|) :
    σ * factor J K t p u * ((proj J K t u).2 - g (proj J K t u).1) ≤ 0 := by
  simp only [read fq.ne nu fu, read fq.ne nv fv,mu,mv,sub_self,smul_zero,add_zero,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul,mul_zero,abs_zero,add_sub_cancel_left] at e
  unfold factor at *
  exact nonpos_of_mul_nonpos_right (by
    have s := mul_nonpos_of_nonneg_of_nonpos fp.pos.le e
    linarith only [s]) fu.pos

theorem LimitTest.signs (h : LimitTest J K t p i j D σ) (l : Lens J K t p D g)
    (f : front J K p i) (y : j = t ∨ SameAngle J K t p j) :
    ∀ᶠ k in 𝓝 i, SameAngle J K t p k → SignedSide J K t p k g σ := by
  obtain ⟨m,_,S,mi,T,mj,test⟩ := h
  have w := l.viewers _ test
  have e := l.mates j y T mj
  have r := (f.near tendsto_const_nhds tendsto_id).1
  filter_upwards [eventually_eventually_nhds.mpr (inter_mem mi r)] with k zone a
  have c : Tendsto (proj J K t) (𝓝 k) (𝓝 (proj J K t p)) := a.2 ▸ angle_ct a.1
  filter_upwards [zone,(depth_ct J K t).continuousAt.eventually_ne a.1,
    c.fst_nhds.eventually w,c.fst_nhds.eventually e]
    with u ⟨hu,fu⟩ nu ⟨q,⟨n,tst⟩,_,eq⟩ ⟨v,hv,nv,ev⟩
  obtain ⟨l,r,d⟩ := tst u hu v hv
  exact signed_match n l r fu nu nv eq ev d

end
end Tame.Angle

end
