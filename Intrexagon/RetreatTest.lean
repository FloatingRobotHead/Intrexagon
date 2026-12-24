module

public import Intrexagon.ExpansionStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d i j k t : ℝ} {m : Mode} {s : Bool}

theorem back_far (f : Far (signal J K.back (-p)) (backwards a) (backwards c)) :
    Far (signal J K p) a c := by
  have x := f.imp back_plus back_minus
  simpa only [Far,back_twice,neg_neg,back_back] using x

theorem back_opposite (f : Far (-signal J K.back (-p)) (backwards a) (backwards c)) :
    Far (-signal J K p) a c := by
  rw [← opposite_signal] at f ⊢
  exact back_far f

theorem FPair.available (h : FPair J K p m a c) (e : ordinate J K p c = k)
    (sg : Signed m k) : Far (level J K p k) a c ∨ Far (-level J K p k) a c := by
  have y : ordinate J K.back (-p) (backwards c) = k := by
    simpa only [ordinate,proj,alt,back_ray] using e
  rcases (BPair.active h).act y sg with ⟨_,f⟩|⟨_,f⟩
  · exact Or.inl (back_far f)
  exact Or.inr (back_opposite f)

theorem Bond.link (h : Bond J K p d b) (f : Bond J K p a c)
    (o : Ordered a b c d p) (b0 : ordinate J K p b = k) (c0 : ordinate J K p c = k) :
    Linked (layer J k) K a b c d p := by
  have x := f.low.mark (f.on.trans c0)
  have y := h.low.mark (h.on.trans b0)
  rw [f.same] at x
  rw [h.same] at y
  exact ⟨o,_,_,_,_,_,_,x,h.high.mark b0,f.high.mark c0,y,f.lt,h.lt⟩

theorem Chosen.retreat_pos (v : Chosen J K p t) (o : Linked J K a b c d p)
    (init : Initial (signal J K p) b d) (dep : Minus (signal J K p) b)
    (past : ∃ u ∈ Ioo a b, 0 < signal J K p u)
    (avail : Far (signal J K p) a c ∨ Far (-signal J K p) a c) :
    Minor.HasCertificate K := by
  rcases avail with f|f
  · exact v.rules.guard o init (Or.inr dep) f
  obtain ⟨u,m,h⟩ := past
  apply v.rules _ _ _ _ o
  exact Or.inl ⟨u,h,Or.inr (Or.inl ⟨m.1,m.2,Or.inr ⟨dep,by simpa only
    [Far,plus_neg,minus_neg] using f⟩⟩)⟩

theorem Chosen.retreat_any (v : Chosen J K p t) (o : Linked J K a b c d p)
    (init : Initial (orients s (signal J K p)) b d)
    (dep : Minus (orients s (signal J K p)) b)
    (past : ∃ u ∈ Ioo a b, 0 < orients s (signal J K p) u)
    (avail : Far (signal J K p) a c ∨ Far (-signal J K p) a c) :
    Minor.HasCertificate K := by
  cases s with
  | true => exact v.retreat_pos o init dep past avail
  | false =>
    apply v.flip.retreat_pos o.opposite
    · rwa [opposite_signal]
    · rwa [opposite_signal]
    · rwa [opposite_signal]
    simpa only [opposite_signal,neg_neg] using avail.symm

theorem Earlier.distinguished (h : Earlier J K p m d c) (cd : c < d) :
    Signed m (ordinate J K p d) ∧ ordinate J K p d ∈ extrema (ordinate J K p) := by
  obtain ⟨s,w⟩ := BlockLE.const h cd
  obtain ⟨x,cx,xd⟩ := exists_between cd
  exact ⟨s,Or.inl ⟨x,w _ ⟨cx.le,xd.le⟩,(show ∀ᶠ u in 𝓝 x, u ∈ Ioo c d from
    Ioo_mem_nhds cx xd).mono fun _ m => (w _ (Ioo_subset_Icc_self m)).le⟩⟩

theorem TurnsIn.prohibit (h : TurnsIn J K p s b d) (choice : LevelChoices J K p m)
    (o : Ordered a b c d p) (B : BPair J K p m b d) (F : FPair J K p m a c)
    (same : Earlier J K p m d c)
    (past : ∃ u ∈ Ioo a b, 0 < orients s (level J K p (ordinate J K p b)) u) :
    Minor.HasCertificate K := by
  obtain ⟨sg,ext⟩ := same.distinguished o.kl
  have cd := BlockLE.link same o.kl.le
  rw [B.active.bond.on] at sg ext cd
  obtain ⟨w,v⟩ := choice _ sg ext b
    ⟨(sub_lt_iff_lt_add.mpr o.pi).trans o.ij,o.jk.trans (o.kl.trans o.lp)⟩ B.active.bond.high rfl
  exact v.retreat_any (B.active.bond.link F.active.bond o rfl cd) h.1 h.2 past (F.available cd sg)

theorem gap_blocks (nb : ¬ Earlier J K p m j i)
    (sg : Signed m (ordinate J K p i)) (eq : ordinate J K p j = ordinate J K p i)
    (live : ∀ u ∈ Icc i j, front J K p u) :
    NonflatGap (level J K p (ordinate J K p i)) i j := by
  by_contra no
  apply nb
  right
  rw [eq]
  refine ⟨sg,?_⟩
  intro u m
  rcases m.1.eq_or_lt with rfl|iu
  · rfl
  rcases m.2.eq_or_lt with rfl|uj
  · exact eq
  exact (live _ m).level_iff.mp (by_contra fun nz => no ⟨u,⟨iu,uj⟩,nz⟩)

end
end Tame.Level

end
