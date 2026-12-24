module

public import Intrexagon.ChordCamera

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Placed Matrix Minor Sight
noncomputable section

def Aim (J : Camera) (K : Knot) (p a c : ℝ) (U : Pt) :=
  ∃ v u w ε : ℕ → ℝ, ∃ G : ℕ → Pt,
    Tendsto v atTop (𝓝 p) ∧ Tendsto u atTop (𝓝 a) ∧ Tendsto w atTop (𝓝 c) ∧
    Tendsto ε atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 U) ∧
    ∀ᶠ n in atTop, 0 < ε n ∧
      proj J K (v n) (u n) = proj J K (v n) (w n) + ε n • G n

def Fixed (J : Camera) (K : Knot) (p a c : ℝ) (U : Pt) :=
  ∃ u w ε : ℕ → ℝ, ∃ G : ℕ → Pt,
    Tendsto u atTop (𝓝 a) ∧ Tendsto w atTop (𝓝 c) ∧
    Tendsto ε atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 U) ∧
    ∀ᶠ n in atTop, 0 < ε n ∧ proj J K p (u n) = proj J K p (w n) + ε n • G n

def Over (J : Camera) (K : Knot) (p b x c d : ℝ) :=
  Cross (proj J K p b) (proj J K p x) (proj J K p c) (proj J K p d)
    (alt J K p b) (alt J K p x) (alt J K p c) (alt J K p d)

def CanAim (J : Camera) (K : Knot) (p a x c d : ℝ) :=
  ∃ U, Inside (proj J K p x) (proj J K p c) (proj J K p d) U ∧ Aim J K p a c U

variable {J : Camera} {K : Knot} {p a b x c d : ℝ} {U : Pt}

theorem Fixed.aim (h : Fixed J K p a c U) : Aim J K p a c U := by
  obtain ⟨u,w,ε,G,cu,cw,ce,cg,ok⟩ := h
  exact ⟨fun _ => p,u,w,ε,G,tendsto_const_nhds,cu,cw,ce,cg,ok⟩

theorem Over.swap (h : Over J K p b x c d) : Over J K p x b c d := Cross.swap h

theorem one_chord (ab : a < b) (bx : b < x) (xc : x < c)
    (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ha : front J K p a) (hb : front J K p b) (hx : front J K p x)
    (hc : front J K p c) (hd : front J K p d)
    (ac : alt J K p a < alt J K p c) (cross : Over J K p b x c d)
    (access : CanAim J K p a x c d) : Minor.HasCertificate K := by
  obtain ⟨U,dir,v,u,w,ε,G,cv,cu,cw,ce,cg,step⟩ := access
  obtain ⟨la,za,_⟩ := ha.near cv cu
  obtain ⟨lb,zb,fb⟩ := hb.near cv tendsto_const_nhds
  obtain ⟨lx,zx,fx⟩ := hx.near cv tendsto_const_nhds
  obtain ⟨lc,zc,fc⟩ := hc.near cv cw
  obtain ⟨ld,zd,fd⟩ := hd.near cv tendsto_const_nhds
  have test := Cross.eventual cross ac dir fb fx fc fd cg za zb zx zc zd ce
    (step.mono fun _ r => r.1)
  have ok : ∀ᶠ n in atTop, Six K (u n) b x (w n) d (v n) := by
    filter_upwards [cu.eventually (gt_mem_nhds ab),cw.eventually (lt_mem_nhds xc),
      cw.eventually (gt_mem_nhds cd),cv.eventually (lt_mem_nhds dp),
      cv.eventually_lt (cu.add_const 1) pa,la,lb,lx,lc,ld,step,test] with n o j k l m A B X C D q r
    exact projective_six o bx j k l m A B X C D q.2 r
  obtain ⟨n,hex⟩ := ok.exists
  exact hex.inscribed

end
end Tame.Chord

end
