module

public import Intrexagon.InitialDirection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j u k x : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem allowed_near {X : Pt} (v : Allowed g a c X.2) :
    ∀ᶠ U in 𝓝 X, Allowed g a c U.2 := by
  rcases v with ⟨n,s⟩|⟨n,s⟩
  · filter_upwards [(continuous_snd.tendsto X).eventually (lt_mem_nhds n)] with U h
    exact Or.inl ⟨h,s⟩
  filter_upwards [(continuous_snd.tendsto X).eventually (gt_mem_nhds n)] with U h
  exact Or.inr ⟨h,s⟩

theorem OffsetWitness.cone (w : OffsetWitness J K p a c k i x j)
    (v : UseLevel J K p .straight) :
    ∃ U, Opens (proj J K p i) (proj J K p x) (proj J K p c) U ∧ Fixed J K p j i U := by
  have z : Allowed (level J K p k) j i (proj J K p x - proj J K p i).2 := by
    change Allowed _ _ _ (ordinate J K p x - ordinate J K p i)
    rw [w.height]
    exact w.direction
  apply combine (P := Fixed J K p j i) (A := proj J K p x - proj J K p i)
    (B := proj J K p i - proj J K p c)
  exact Or.inl ((allowed_near z).mono fun U r =>
    (v rfl).1.fixed (v rfl).2 w.bond.low w.bond.high w.bond.same w.bond.lt.ne w.height r)

theorem OffsetWitness.straight (w : OffsetWitness J K p a c k i x j)
    (v : Regular J K p t .straight) (F : Bond J K p a c)
    (f : Permits J K p .straight a c (k - ordinate J K p c)) : Minor.HasCertificate K := by
  obtain ⟨U,o,z⟩ := w.cone v.multi
  have room : Room J K p a c (proj J K p i - proj J K p c) := by
    apply Permits.room _ v F
    change Permits _ _ _ _ _ _ (ordinate J K p i - ordinate J K p c)
    rwa [w.height]
  obtain ⟨ai,ic,cj,jp,pa⟩ := w.order
  exact interleave ai ic cj jp pa (ai.trans w.ix) w.xc F.low w.bond.high w.live F.high
    w.bond.low F.lt w.bond.lt w.bond.same w.off o z (Or.inl room)

theorem reverse_allowed (h : Allowed (level J K p k) j i u) :
    Allowed (level J K.back (-p) k) (backwards j) (backwards i) u := by
  rcases h with ⟨n,s⟩|⟨n,s⟩
  · exact Or.inl ⟨n,s.imp back_plus back_minus⟩
  right
  refine ⟨n,?_⟩
  simp only [Far,plus_neg,minus_neg] at s ⊢
  exact s.imp back_minus back_plus

theorem turned_area (X B C : Pt) : Chord.t C X B = -Chord.t B X C := by
  rw [Chord.t,Chord.t,det_cycle C B X,det_turn (X-C)]

theorem OffsetWitness.plane (w : OffsetWitness J K p a c k i x j)
    (v : Regular J K p t .plane) (F : Bond J K p a c) (zero : k = 0)
    (nz : ordinate J K p c ≠ 0) (f : Permits J K p .plane a c (k - ordinate J K p c)) :
    Minor.HasCertificate K := by
  have full : OrdinaryFull J K p a c := f.resolve_right
    (fun e => e.1.elim nz (by intro u; cases u))
  have u : CompletePair J K p .plane a c := Or.inl full
  have all := u.reverse.fixed v.back.multi F.back (fun _ => by rwa [back_ordinate])
  have room : Room J K.back (-p) (backwards j) (backwards i)
      (proj J K.back (-p) (backwards x) - proj J K.back (-p) (backwards i)) := by
    apply Permits.room _ v.back w.bond.back
    right
    rw [Prod.snd_sub]
    change Signed _ (ordinate _ _ _ _) ∧ Allowed _ _ _
      (ordinate _ _ _ _ - ordinate _ _ _ _)
    rw [back_ordinate,back_ordinate,w.height]
    exact ⟨Or.inl zero,reverse_allowed w.direction⟩
  have fx : front J K.back (-p) (backwards x) := by rw [front,back_ray]; exact w.live
  have off : Chord.t (proj J K.back (-p) (backwards c)) (proj J K.back (-p) (backwards x))
      (proj J K.back (-p) (backwards i)) ≠ 0 := by
    rw [turned_area,neg_ne_zero]
    simpa only [proj,alt,back_ray] using w.off
  obtain ⟨jc,ci,ia,ap,pj⟩ := Ordered.reversed w.order
  have cx : backwards c < backwards x := sub_lt_sub_left w.xc _
  have xi : backwards x < backwards i := sub_lt_sub_left w.ix _
  apply Minor.HasCertificate.back
  exact interleave jc ci ia ap pj (jc.trans cx) xi w.bond.back.low F.back.high fx w.bond.back.high
    F.back.low w.bond.back.lt F.back.lt F.back.same off
    (V := proj J K.back (-p) (backwards x) - proj J K.back (-p) (backwards i))
    ⟨1,1,one_pos,one_pos,by rw [one_smul,one_smul,sub_add_sub_cancel]⟩ (all _)
    (Or.inr ⟨cx,room⟩)

theorem Interlace.different (w : Interlace J K p a b c d)
    (v : Regular J K p t m) (choice : LevelChoices J K p m)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (bact : StraddleB J K p m b d)
    (f : Permits J K p m a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  by_cases full : CompletePair J K p m d b
  · exact w.complete v ne full f
  obtain ⟨i,x,j,g⟩ := w.select choice ne bact full
  cases m with
  | straight => exact g.straight v w.first f
  | plane =>
    have z : ordinate J K p b = 0 := by_contra fun h => full (Or.inl (bact.ordinary h))
    exact g.plane v w.first z (fun e => ne (z.trans e.symm)) f

end
end Tame.Level

end
