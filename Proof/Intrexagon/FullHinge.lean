module

public import Intrexagon.OneSidedSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b d p t h x e z y w L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ}
  {s : Bool}

theorem Chosen.hinge_side (v : Chosen J K p t) (absent : ¬ Minor.HasCertificate K)
    (ab : a < b) (bh : b < h) (hd : h < d) (dp : d < p) (pa : p < a+1)
    (ma : AtPlane J K p a x e) (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y)
    (md : AtPlane J K p d x w) (ez : e < z) (zy : z < y) (wz : w < z)
    (l : Left (orients s (signal J K p)) b)
    (n : Right (orients (!s) (signal J K p)) b)
    (occ : ∃ i ∈ Ioo b d, 0 < orients s (signal J K p) i)
    (front : ∀ u ∈ Ioo b h, 0 < J.L (ray K p u)) :
    ¬ Left (orients (!s) (signal J K p)) b ∧
      ∀ i ∈ Ioo b h, orients s (signal J K p) i ≤ 0 := by
  cases s with
  | true =>
    exact v.clean.hinge v.faithful v.rules absent ab bh hd dp pa ma mb mh md
      ez zy wz l n occ front
  | false =>
    have hv := v.flip
    have H := hv.clean.hinge hv.faithful hv.rules absent ab bh hd dp pa
      (flip_mark ma) (flip_mark mb) (flip_mark mh) (flip_mark md) ez zy wz
    rw [opposite_signal,neg_neg] at H
    exact H l n occ front

theorem TerminalB.hinge (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (la : L ≤ a) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (ab : a < b) (bh : b < h) (hd : h < d)
    (f : Bond J K p a b) (u : Bond J K p b h)
    (l : Left (orients s (level J K p (ordinate J K p b))) b)
    (n : Right (orients (!s) (level J K p (ordinate J K p b))) b)
    (fin : FinalSign J K p (ordinate J K p b) s b d) :
    ¬ Left (orients (!s) (level J K p (ordinate J K p b))) b ∧
      ∀ i ∈ Ioo b h, orients s (level J K p (ordinate J K p b)) i ≤ 0 := by
  have pa : p < a+1 := r.pl.trans_le (by gcongr)
  have dp := dr.trans_lt r.rp
  have low := B.active.bond
  obtain ⟨_,ch⟩ := sg.chosen v.reg v.levels.1
    ⟨(sub_lt_iff_lt_add.mpr pa).trans ab,B.lt.trans dp⟩ f.high rfl
  have ma := f.low.mark f.on
  have mh := u.high.mark u.on.symm
  have md := low.low.mark low.on
  rw [f.same] at ma
  rw [← u.same] at mh
  rw [low.same] at md
  exact ch.hinge_side v.absent ab bh hd dp pa ma (f.high.mark rfl) mh md f.lt u.lt low.lt l n
    fin.occurs (fun _ m => r.live _ ⟨la.trans (ab.trans m.1).le,(m.2.trans hd).le.trans dr⟩)

end
end Tame.Level

end
