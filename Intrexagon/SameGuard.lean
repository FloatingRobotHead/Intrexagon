module

public import Intrexagon.FullSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d t k x : ℝ} {m : Mode} {s : Bool}

theorem Chosen.initial_guard (v : Chosen J K p t) (l : Linked J K a b c d p)
    (h : Initial (orients s (signal J K p)) b d)
    (n : Far (orients s (signal J K p)) d b)
    (f : Far (orients s (signal J K p)) a c) : Minor.HasCertificate K := by
  cases s with
  | true => exact v.rules.guard l h n f
  | false =>
    apply v.flip.rules.guard l.opposite <;> rw [opposite_signal] <;> assumption

theorem Chosen.full_guard (v : Chosen J K p t) (l : Linked J K a b c d p)
    (h : Full (signal J K p) d b) (f : Far (orients s (signal J K p)) a c)
    (m : x ∈ Ioo b d) (pos : 0 < orients s (signal J K p) x) :
    Minor.HasCertificate K := by
  obtain ⟨_,_,_,_,_,_,_,_,c0,_⟩ := l.two
  apply v.rules _ _ _ _ l
  cases s with
  | true => exact Or.inl (Support.after c0.level f h m.1 m.2 pos)
  | false => exact Or.inr (Support.after (by simp [c0.level]) f h.neg m.1 m.2 pos)

structure Shared (J : Camera) (K : Knot) (p a b c d k : ℝ) (m : Mode) : Prop
    extends Interlace J K p a b c d where
  signed : Signed m k
  onB : ordinate J K p b = k
  onF : ordinate J K p c = k
  anchor : ∃ t, Chosen (layer J k) K p t

theorem Interlace.shared (w : Interlace J K p a b c d)
    (v : Regular J K p t m) (q : LevelChoices J K p m)
    (eq : ordinate J K p b = ordinate J K p c)
    (h : Distinguished J K p m (ordinate J K p b)) :
    Shared J K p a b c d (ordinate J K p b) m := by
  refine ⟨w,h.1,rfl,eq.symm,h.chosen v q ?_ w.second.high rfl⟩
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  exact ⟨(sub_lt_iff_lt_add.mpr pa).trans ab,bc.trans (cd.trans dp)⟩

theorem Shared.link (w : Shared J K p a b c d k m) :
    Linked (layer J k) K a b c d p := w.second.link w.first w.order w.onB w.onF

theorem Shared.initial (w : Shared J K p a b c d k m)
    (h : Initial (orients s (level J K p k)) b d)
    (n : Far (orients s (level J K p k)) d b)
    (f : Far (orients s (level J K p k)) a c) : Minor.HasCertificate K := by
  obtain ⟨_,z⟩ := w.anchor
  exact z.initial_guard w.link h n f

theorem Shared.occurs (w : Shared J K p a b c d k m)
    (B : CompletePair J K p m d b) (f : Far (orients s (level J K p k)) a c)
    (mx : x ∈ Ioo b d) (pos : 0 < orients s (level J K p k) x) : Minor.HasCertificate K := by
  obtain ⟨_,z⟩ := w.anchor
  exact z.full_guard w.link (B.signs w.second w.onB) f mx pos

theorem Shared.active (w : Shared J K p a b c d k m)
    (B : StraddleB J K p m b d) (F : CompletePair J K p m a c) : Minor.HasCertificate K := by
  have h := F.signs w.first w.onF
  rcases B.act w.onB w.signed with ⟨i,n⟩|⟨i,n⟩
  · exact w.initial (s := true) i n h.1
  exact w.initial (s := false) i n h.2

end
end Tame.Level

end
