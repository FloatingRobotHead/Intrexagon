module

public import Intrexagon.HighExcursion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i u x L l r R h : ℝ} {s : Bool} {P : Set ℝ}

theorem Interlace.hit_with (w : Interlace J K p a b c d)
    (v : Regular J K p t .straight) (mx : x ∈ Ioo a c)
    (dir : Allowed (level J K p (ordinate J K p b)) d b (ordinate J K p x - ordinate J K p b))
    (off : Chord.t (proj J K p b) (proj J K p x) (proj J K p c) ≠ 0)
    (last : Permits J K p .straight a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  have z : Allowed (level J K p (ordinate J K p b)) d b (proj J K p x - proj J K p b).2 := dir
  have l := v.multi rfl
  have u := w.second
  obtain ⟨U,o,f⟩ := combine (P := Fixed J K p d b) (A := proj J K p x - proj J K p b)
    (B := proj J K p b - proj J K p c) (Or.inl ((allowed_near z).mono fun _ r =>
      l.1.fixed l.2 u.low u.high u.same u.lt.ne rfl r))
  have room : Room J K p a c (proj J K p b - proj J K p c) :=
    Permits.room last v w.first
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  have fx := w.live x ⟨mx.1.le,(mx.2.trans cd).le⟩
  exact interleave ab bc cd dp pa mx.1 mx.2 w.first.low u.high fx w.first.high u.low
    w.first.lt u.lt u.same off o f (Or.inl room)

theorem Interlace.reverse_hit (w : Interlace J K p a b c d)
    (v : Regular J K p t .straight) (mx : x ∈ Ioo c d)
    (dir : Allowed (level J K p (ordinate J K p c)) a c (ordinate J K p x - ordinate J K p c))
    (off : Chord.t (proj J K p c) (proj J K p x) (proj J K p b) ≠ 0)
    (last : Allowed (level J K p (ordinate J K p b)) d b (ordinate J K p c - ordinate J K p b)) :
    Minor.HasCertificate K := by
  apply Minor.HasCertificate.back
  apply w.reverse.hit_with v.back
    (show backwards x ∈ Ioo (backwards d) (backwards b) from
      ⟨sub_lt_sub_left mx.2 _,sub_lt_sub_left (w.order.jk.trans mx.1) _⟩)
  · rw [back_ordinate,back_ordinate]
    exact reverse_allowed dir
  · simpa only [proj,alt,back_ray] using off
  refine Or.inr ⟨Or.inr rfl,?_⟩
  simp only [back_ordinate]
  exact reverse_allowed last

theorem Stable.sign_of_level (h₀ : Stable J K p L t R)
    (mi : i ∈ Icc L R) (ne : ordinate J K p i ≠ 0) :
    Allowed (signal J K p) t l (ordinate J K p i) := by
  have v := (h₀.live _ mi).pos
  have z : ordinate J K p i = alt J K p i * signal J K p i := rfl
  have cg := continuous_signal J K p
  rcases ne.lt_or_gt with n|n
  · have b : signal J K p i < 0 := lt_of_not_ge fun x =>
      n.not_ge (z.symm ▸ mul_nonneg v.le x)
    exact Or.inr ⟨n,Or.inl ((plus_neg _ _).mpr
      ((h₀.share _ mi).2 ((cg.continuousAt.eventually (gt_mem_nhds b)).frequently)))⟩
  have b : 0 < signal J K p i := lt_of_not_ge fun x =>
    n.not_ge (z.symm ▸ mul_nonpos_of_nonneg_of_nonpos v.le x)
  exact Or.inl ⟨n,Or.inl ((h₀.share _ mi).1
    ((cg.continuousAt.eventually (lt_mem_nhds b)).frequently))⟩

theorem Stable.far_side (r0 : Stable J K p L t R)
    (v : Survey J K p t .straight) (w : Interlace J K p a l h t) (la : L ≤ a)
    (n : ordinate J K p h ≠ 0) (init : Initial (orients s (level J K p (ordinate J K p h))) h t)
    (stop : orients s (level J K p (ordinate J K p h)) t ≤ 0) :
    ¬ Access J K p (ordinate J K p h) s a h := by
  intro y
  have z := chosen_zero v.reg.v
  have vl := w.second.on.symm.trans z
  have lh := la.trans (w.order.ij.trans w.order.jk).le
  have ht := w.order.kl
  obtain ⟨x,mx,u⟩ := init.2 t (right_mem_Ioc.mpr ht) init.1
  obtain ⟨i,mi,pos,e⟩ := excursion_off v (r0.walk lh r0.tr.le)
    (r0.small lh r0.tr.le) rfl (z.trans_ne n.symm) stop mx u
  have fi := r0.live i ⟨lh.trans mi.1.le,mi.2.le.trans r0.tr.le⟩
  apply v.absent
  refine w.reverse_hit v.reg mi (allowed_excursion fi pos y) ?_ ?_
  · rw [← w.second.same]
    exact e
  rw [vl,level_zero,sub_zero]
  exact r0.sign_of_level ⟨lh,(ht.trans r0.tr).le⟩ n

end
end Tame.Level

end
