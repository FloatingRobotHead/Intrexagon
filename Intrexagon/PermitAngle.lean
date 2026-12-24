module

public import Intrexagon.ShiftedLine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def Permits (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (a c y : ℝ) :=
  OrdinaryFull J K p a c ∨ (Signed m (ordinate J K p c) ∧
    Allowed (level J K p (ordinate J K p c)) a c y)

def CompletePair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (a c : ℝ) :=
  OrdinaryFull J K p a c ∨ (Signed m (ordinate J K p c) ∧
    Full (level J K p (ordinate J K p c)) a c)

variable {J : Camera} {K : Knot} {p L t R a b c d z : ℝ} {m : Mode} {U : Pt}

theorem CompletePair.permit (f : CompletePair J K p m a c) (nz : z ≠ 0) :
    Permits J K p m a c z := by
  rcases f with o|⟨s,h⟩
  · exact Or.inl o
  exact Or.inr ⟨s,nz.lt_or_gt.elim (fun n => Or.inr ⟨n,h.2⟩) (fun n => Or.inl ⟨n,h.1⟩)⟩

theorem Permits.room (e : Permits J K p m a c U.2) (v : Regular J K p t m)
    (f : Bond J K p a c) : Room J K p a c U := by
  rcases e with o|⟨s,h⟩
  · exact o.room _
  rcases s with zero|rfl
  · obtain ⟨u,w⟩ := f.level_marks zero
    rw [layer_zero] at u w
    rw [zero,level_zero] at h
    exact signed_room v.v u w f.lt.ne h
  obtain ⟨l,q⟩ := v.multi rfl
  have near : ∀ᶠ V in 𝓝 U, Allowed (level J K p (ordinate J K p c)) a c V.2 := by
    rcases h with ⟨n,s⟩|⟨n,s⟩
    · filter_upwards [(continuous_snd.tendsto U).eventually (lt_mem_nhds n)] with V h
      exact Or.inl ⟨h,s⟩
    filter_upwards [(continuous_snd.tendsto U).eventually (gt_mem_nhds n)] with V h
    exact Or.inr ⟨h,s⟩
  exact near.mono fun V z => (l.fixed q f.low f.high f.same f.lt.ne rfl z).aim

theorem CompletePair.fixed (h : CompletePair J K p m a c)
    (s : UseLevel J K p m) (f : Bond J K p a c) (away : m = .plane → ordinate J K p c ≠ 0) :
    OrdinaryFull J K p a c := by
  rcases h with o|⟨a,h⟩
  · exact o
  cases m with
  | plane => exact (away rfl (a.resolve_right (by intro e; cases e))).elim
  | straight => exact (s rfl).1.full (s rfl).2 f.low f.high f.same f.lt.ne rfl h

theorem ordinary_back {i j : ℝ} (h : OrdinaryFull J K p i j) :
    OrdinaryFull J K.back (-p) (backwards i) (backwards j) := by
  intro U
  obtain ⟨u,v,ε,G,cu,cv,ce,cg,a⟩ := h U
  refine ⟨backwards ∘ u,backwards ∘ v,ε,G,(back_cont.tendsto _).comp cu,
    (back_cont.tendsto _).comp cv,ce,cg,?_⟩
  simpa only [Function.comp_apply,proj,alt,back_ray] using a

theorem CompletePair.reverse (h : CompletePair J K p m a c) :
    CompletePair J K.back (-p) m (backwards a) (backwards c) := by
  rcases h with o|⟨s,f⟩
  · exact .inl (ordinary_back o)
  right
  rw [back_ordinate]
  refine ⟨s,f.1.imp back_plus back_minus,?_⟩
  have g := f.2
  simp only [Far,plus_neg,minus_neg] at g ⊢
  exact g.imp back_minus back_plus

theorem Regular.full_first (v : Regular J K p t m)
    (o : Ordered a b c d p) (F : Bond J K p a c) (B : Bond J K p d b)
    (live : ∀ i ∈ Ioo a c, front J K p i) (all : OrdinaryFull J K p d b)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (f : Permits J K p m a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  obtain ⟨u,⟨au,uc⟩,off⟩ := F.outside v.avoid_self o.ij o.jk ne live
  have w : Opens (proj J K p b) (proj J K p u) (proj J K p c)
      (proj J K p u - proj J K p c) :=
    ⟨1,1,one_pos,one_pos,by rw [one_smul,one_smul,sub_add_sub_cancel]⟩
  exact interleave o.ij o.jk o.kl o.lp o.pi au uc F.low B.high (live _ ⟨au,uc⟩) F.high B.low
    F.lt B.lt B.same off w (all _) (Or.inl (Permits.room f v F))

structure Interlace (J : Camera) (K : Knot) (p a b c d : ℝ) : Prop where
  order : Ordered a b c d p
  first : Bond J K p a c
  second : Bond J K p d b
  live : ∀ i ∈ Icc a d, front J K p i

theorem Interlace.reverse (w : Interlace J K p a b c d) :
    Interlace J K.back (-p) (backwards d) (backwards c) (backwards b) (backwards a) :=
  ⟨w.order.reversed,w.second.back,w.first.back,back_live w.live⟩

theorem Interlace.inside (w : Interlace J K p a b c d) :
    ∀ i ∈ Ioo a c, front J K p i :=
  fun _ q => w.live _ ⟨q.1.le,q.2.le.trans w.order.kl.le⟩

theorem Target.interlace (h : Target J K p L t R) (la : L ≤ a) (ab : a < b)
    (bc : b < c) (cd : c < d) (dr : d ≤ R) (F : Bond J K p a c) (B : Bond J K p d b) :
    Interlace J K p a b c d :=
  ⟨⟨ab,bc,cd,dr.trans_lt h.rp,h.pl.trans_le (by gcongr)⟩,F,B,
    fun _ u => h.live _ (Icc_subset_Icc la dr u)⟩

theorem Interlace.complete (w : Interlace J K p a b c d) (v : Regular J K p t m)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (full : CompletePair J K p m d b)
    (f : Permits J K p m a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  by_cases h : m = .plane ∧ ordinate J K p b = 0
  · obtain ⟨rfl,bz⟩ := h
    have cz : ordinate J K p c ≠ 0 := fun e => ne (bz.trans e.symm)
    have first : OrdinaryFull J K p a c := f.resolve_right
      (fun e => e.1.elim cz (by intro p; cases p))
    have rev := w.reverse
    apply Minor.HasCertificate.back
    apply v.back.full_first rev.order rev.first rev.second rev.inside
    · have z : CompletePair J K p .plane a c := Or.inl first
      exact z.reverse.fixed v.back.multi rev.second (fun _ => by rwa [back_ordinate])
    · rwa [back_ordinate,back_ordinate,ne_comm]
    exact full.reverse.permit (by rw [back_ordinate,back_ordinate]; exact sub_ne_zero.mpr ne.symm)
  exact v.full_first w.order w.first w.second w.inside
    (full.fixed v.multi w.second (fun e z => h ⟨e,z⟩)) ne f

end
end Tame.Level

end
