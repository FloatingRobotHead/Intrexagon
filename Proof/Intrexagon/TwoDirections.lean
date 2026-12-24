module

public import Intrexagon.OneChord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed
noncomputable section

def Room (J : Camera) (K : Knot) (p a c : ℝ) (W : Pt) :=
  ∀ᶠ U in 𝓝 W, Aim J K p a c U

def OrdinaryFull (J : Camera) (K : Knot) (p a c : ℝ) :=
  ∀ U : Pt, Fixed J K p a c U

variable {J : Camera} {K : Knot} {p a b x c d : ℝ} {V W : Pt}

theorem OrdinaryFull.room (h : OrdinaryFull J K p a c) (W : Pt) : Room J K p a c W :=
  Eventually.of_forall fun U => (h U).aim

theorem combine {P : Pt → Prop} {A B : Pt}
    (r : (∀ᶠ U in 𝓝 A, P U) ∨ (∀ᶠ U in 𝓝 B, P U)) :
    ∃ U, (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ U = α • A + β • B) ∧ P U := by
  rcases r with l|h
  · have cv : Tendsto (fun n => A + scale n • B) atTop (𝓝 A) := by
      simpa only [zero_smul,add_zero] using (scale_small.smul_const B).const_add A
    obtain ⟨n,pn⟩ := (cv.eventually l).exists
    exact ⟨_,⟨1,scale n,one_pos,scale_pos _,by rw [one_smul]⟩,pn⟩
  have cv : Tendsto (fun n => scale n • A + B) atTop (𝓝 B) := by
    simpa only [zero_smul,zero_add] using (scale_small.smul_const A).add_const B
  obtain ⟨n,pn⟩ := (cv.eventually h).exists
  exact ⟨_,⟨scale n,1,scale_pos _,one_pos,by rw [one_smul]⟩,pn⟩

theorem can_aim (h : Room J K p a c (proj J K p x - proj J K p c) ∨
      Room J K p a c (proj J K p d - proj J K p c)) :
    CanAim J K p a x c d := combine h

theorem interleave (ab : a < b) (bc : b < c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ax : a < x) (xc : x < c)
    (ha : front J K p a) (hb : front J K p b) (hx : front J K p x)
    (hc : front J K p c) (hd : front J K p d)
    (ac : alt J K p a < alt J K p c) (db : alt J K p d < alt J K p b)
    (same : proj J K p d = proj J K p b)
    (off : t (proj J K p b) (proj J K p x) (proj J K p c) ≠ 0)
    (open_dir : Opens (proj J K p b) (proj J K p x) (proj J K p c) V)
    (move : Fixed J K p d b V)
    (last : Room J K p a c (proj J K p b - proj J K p c) ∨
      (b < x ∧ Room J K p a c (proj J K p x - proj J K p c))) :
    Minor.HasCertificate K := by
  obtain ⟨u,w,ε,G,cu,cw,_,cg,step⟩ := move
  have cp := tendsto_const_nhds (x := p) (f := (atTop : Filter ℕ))
  obtain ⟨lu,zu,fu⟩ := hd.near cp cu
  obtain ⟨lw,zw,fw⟩ := hb.near cp cw
  rw [same] at fu
  have cross := open_dir.eventual off db fw tendsto_const_nhds tendsto_const_nhds fu cg
    zw (tendsto_const_nhds (x := alt J K p x)) (tendsto_const_nhds (x := alt J K p c)) zu step
  have final : ∀ᶠ n in atTop, Room J K p a c (proj J K p (u n) - proj J K p c) ∨
      (w n < x ∧ Room J K p a c (proj J K p x - proj J K p c)) := by
    rcases last with h|⟨bx,h⟩
    · exact ((fu.sub_const (proj J K p c)).eventually h.eventually_nhds).mono
        fun _ k => Or.inl k
    exact (cw.eventually (gt_mem_nhds bx)).mono fun _ k => Or.inr ⟨k,h⟩
  have bx : b ≠ x := by
    rintro rfl
    exact off (by simp [t,det]; ring)
  have away := cw.eventually (eventually_ne_nhds bx)
  obtain ⟨n,cr,ln,mn,aw,wc,cu',up,f,ne⟩ := (cross.and (lu.and (lw.and
    ((cw.eventually (lt_mem_nhds ab)).and ((cw.eventually (gt_mem_nhds bc)).and
    ((cu.eventually (lt_mem_nhds cd)).and ((cu.eventually (gt_mem_nhds dp)).and
    (final.and away)))))))).exists
  rcases ne.lt_or_gt with wx|xw
  · exact one_chord aw wx xc cu' up pa ha mn hx hc ln ac cr
      (can_aim (f.elim Or.inr (fun q => Or.inl q.2)))
  · exact one_chord ax xw wc cu' up pa ha hx mn hc ln ac (Cross.swap cr)
      (can_aim (Or.inr (f.resolve_right fun r => r.1.asymm xw)))

end
end Tame.Chord

end
