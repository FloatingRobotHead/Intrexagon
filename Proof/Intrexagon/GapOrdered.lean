module

public import Intrexagon.TerminalMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Horizontal
noncomputable section

variable {b d p t i L R u h x z y e : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ}
  {s : Bool}

theorem Chosen.ordered_gap (v : Chosen J K p t) (hd : h < d)
    (dp : d < p) (pb : p < b+1) (mb : AtPlane J K p b x z)
    (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e) (high : z < y) (low : e < z)
    (live : ∀ i ∈ Ioo b d, 0 < J.L (ray K p i))
    (init : Initial (-(signal J K p)) b d) (miss : ¬ Minus (signal J K p) b)
    (plus : Plus (signal J K p) b) (bu : b < u) (uh : u < h)
    (pos : 0 < signal J K p u) : Minor.HasCertificate K := by
  have cg := continuous_signal J K p
  obtain ⟨q,⟨bq,qu⟩,block,listedQ,neg⟩ := initial_oriented (s := false)
    cg bu (uh.trans hd) mb.level pos.ne' init (fun w => miss ((plus_neg _ _).mp w))
  have pin : b ∈ pins (signal J K p) t :=
    Or.inr (Or.inr ⟨plus.mono (fun _ w => w.ne'),Or.inl ⟨q,bq,block⟩⟩)
  have qp : q ∈ pins (signal J K p) t := Or.inr (Or.inr listedQ)
  have minus : Minus (signal J K p) q := (plus_neg _ _).mp (neg.mono fun _ w => w.2)
  obtain ⟨r,⟨ur,rh⟩,rz,rp,pr⟩ := right_endpoint (t := t) cg uh pos mh.level.le
  have strict := rh.lt_of_ne fun w => v.clean.distinct mb mh high.ne pin (w ▸ rp)
  have qr := qu.trans ur
  have rd := strict.trans hd
  obtain ⟨A,U,mq⟩ : ∃ A U, AtPlane J K p q A U :=
    ⟨_,_,site (block q ⟨bq.le,le_rfl⟩) (live q ⟨bq,qr.trans rd⟩)⟩
  obtain ⟨C,V,mr⟩ : ∃ C V, AtPlane J K p r C V :=
    ⟨_,_,site rz (live r ⟨bq.trans qr,rd⟩)⟩
  have ne := v.clean.away v.faithful mb mq pin qp bq (qr.trans (rd.trans (dp.trans pb)))
  have nc := v.clean.away v.faithful mb mr pin rp (bq.trans qr) (rd.trans (dp.trans pb))
  obtain ⟨B,Q,H,D,th,td⟩ := v.clean.unit_frame mb mq mh md pin ne high.ne low.ne'
  have R := reframed mr (A-x)⁻¹ x
  have nc' : 0 ≠ change C (A-x)⁻¹ x := by
    simp [change,sub_ne_zero.mpr ne,sub_ne_zero.mpr nc]
  exact gap bq strict hd dp pb B plus Q R (Or.inl ⟨qr,minus,pr⟩) H D th.both.2 td.both.2 nc' high low

theorem Chosen.gap_side (v : Chosen J K p t) (hd : h < d)
    (dp : d < p) (pb : p < b+1) (mb : AtPlane J K p b x z)
    (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e) (high : z < y) (low : e < z)
    (live : ∀ i ∈ Ioo b d, 0 < J.L (ray K p i))
    (init : Initial (orients s (signal J K p)) b d)
    (miss : ¬ Plus (orients s (signal J K p)) b) (nf : ¬ Flat (signal J K p) b)
    (bu : b < u) (uh : u < h) (pos : 0 < orients (!s) (signal J K p) u) :
    Minor.HasCertificate K := by
  cases s with
  | false =>
    have no : ¬ Minus (signal J K p) b := fun g => miss ((plus_neg _ _).mpr g)
    have yes : Plus (signal J K p) b := by_contra fun g => nf (flat_iff.mpr ⟨g,no⟩)
    exact v.ordered_gap hd dp pb mb mh md high low live init no yes bu uh pos
  | true =>
    have yes : Minus (signal J K p) b := by_contra fun g => nf (flat_iff.mpr ⟨miss,g⟩)
    refine v.flip.ordered_gap hd dp pb (flip_mark mb) (flip_mark mh) (flip_mark md)
      high low live ?_ ?_ ?_ bu uh ?_
    · rw [opposite_signal,neg_neg]
      exact init
    · rw [opposite_signal,minus_neg]
      exact miss
    · rw [opposite_signal,plus_neg]
      exact yes
    · rw [opposite_signal]
      exact pos

theorem TerminalB.no_high (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (init : Initial (orients s (level J K p (ordinate J K p b))) b d)
    (miss : ¬ Plus (orients s (level J K p (ordinate J K p b))) b)
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (fin : FinalSign J K p (ordinate J K p b) (!s) b d)
    (bh : b < h) (hd : h < d) (dh : Earlier J K p m d h) :
    ¬ Bond J K p b h := by
  intro high
  have low := B.active.bond
  have pb : p < b+1 := r.pl.trans_le (by gcongr)
  have dp := dr.trans_lt r.rp
  obtain ⟨w,ch⟩ := sg.chosen v.reg v.levels.1
    ⟨sub_lt_iff_lt_add.mpr pb,B.lt.trans dp⟩ high.low rfl
  obtain ⟨u,⟨bu,uh⟩,pos⟩ := (fin.retarget (Or.inl hd.le) dh high.on.symm low.on
    (r.walk (lb.trans B.lt.le) (hd.le.trans dr)) (r.walk (lb.trans bh.le) dr)).occurs
  have mh := high.high.mark high.on.symm
  have md := low.low.mark low.on
  rw [← high.same] at mh
  rw [low.same] at md
  exact v.absent (ch.gap_side hd dp pb (high.low.mark rfl) mh md high.lt low.lt
    (fun _ m => r.live _ ⟨lb.trans m.1.le,m.2.le.trans dr⟩) init miss nf bu uh pos)

end
end Tame.Level

end
