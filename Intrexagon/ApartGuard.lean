module

public import Intrexagon.LineTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t i : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U W : Pt}

theorem det_shift (e : det V (W - U) = 0) (A : Pt) :
    det V (A - W) = det V (A - U) := by
  rw [det_sub_target A W U,e,sub_zero]

structure LineLaw (J : Camera) (K : Knot) (p : ℝ) (m : Mode) : Prop where
  faithful : Faithful J
  split : Split J K p
  traced : ∀ {a c : ℝ} {V U : Pt}, Bond J K p a c → V ≠ 0 →
    det V (proj J K p c - U) = 0 →
    TraceOf (fun i => det V (proj J K p i - U) = 0) a →
    TraceOf (fun i => det V (proj J K p i - U) = 0) c →
    V.2 = 0 ∧ Distinguished J K p m (ordinate J K p c)

theorem Listed.lines (h : Listed J K p m) (ff : Faithful J) (av : Avoid J K p p) :
    LineLaw J K p m := by
  refine ⟨ff,h.split ff,?_⟩
  intro a c V U f nz on ha hc
  exact f.traces ff av h nz (ha.mono fun _ r => (det_shift on _).trans r)
    (hc.mono fun _ r => (det_shift on _).trans r)

theorem Regular.lines (v : Regular J K p t m) (h : Listed J K p m) : LineLaw J K p m :=
  h.lines v.v.faithful v.avoid_self

theorem Bond.outside_ray (f : Bond J K p a c) (w : LineLaw J K p m)
    (ac : a < c) (nz : V ≠ 0)
    (ordinary : ¬ Distinguished J K p m (ordinate J K p c)) :
    ∃ i ∈ Ioo a c, det V (proj J K p i - proj J K p c) ≠ 0 := by
  by_contra! all
  exact ordinary (w.traced f nz (U := proj J K p c) (by simp [det]) (trace_Ioo ac all (left_mem_Icc.mpr ac.le))
    (trace_Ioo ac all (right_mem_Icc.mpr ac.le))).2

theorem Interlace.apart (w : Interlace J K p a b c d) (h : LineLaw J K p m)
    (ne : proj J K p b ≠ proj J K p c)
    (ordinary : ¬ Distinguished J K p m (ordinate J K p c))
    (F : OrdinaryFull J K p a c) (B : OrdinaryFull J K p d b) : Minor.HasCertificate K := by
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  obtain ⟨u,⟨au,uc⟩,off⟩ := w.first.outside_ray h (ab.trans bc) (sub_ne_zero.mpr ne) ordinary
  have z : Opens (proj J K p b) (proj J K p u) (proj J K p c)
      (proj J K p u - proj J K p c) :=
    ⟨1,1,one_pos,one_pos,by rw [one_smul,one_smul,sub_add_sub_cancel]⟩
  exact interleave ab bc cd dp pa au uc w.first.low w.second.high (w.inside _ ⟨au,uc⟩)
    w.first.high w.second.low w.first.lt w.second.lt w.second.same off z (B _) (Or.inl (F.room _))

def Fourfold (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  ∀ {a b c d}, Interlace J K p a b c d → proj J K p b = proj J K p c →
    ¬ Distinguished J K p m (ordinate J K p c) →
    OrdinaryFull J K p a c → OrdinaryFull J K p d b → Minor.HasCertificate K

theorem CompletePair.off_list (F : CompletePair J K p m a c)
    (h : ¬ Distinguished J K p m (ordinate J K p c))
    (s : UseLevel J K p m) (f : Bond J K p a c) : OrdinaryFull J K p a c :=
  F.fixed s f (fun _ => nondist_zero h)

theorem Interlace.unlisted (w : Interlace J K p a b c d) (v : Regular J K p t m)
    (h : Listed J K p m) (ff : Fourfold J K p m)
    (ordinary : ¬ Distinguished J K p m (ordinate J K p c))
    (F : CompletePair J K p m a c) (B : OrdinaryFull J K p d b) : Minor.HasCertificate K := by
  have f := F.off_list ordinary v.multi w.first
  exact (eq_or_ne (proj J K p b) (proj J K p c)).elim (fun e => ff w e ordinary f B)
    (fun n => w.apart (v.lines h) n ordinary f B)

theorem Interlace.full_active (w : Interlace J K p a b c d) (v : Regular J K p t m)
    (h : Listed J K p m) (q : LevelChoices J K p m) (ff : Fourfold J K p m)
    (F : CompletePair J K p m a c) (B : StraddleB J K p m b d) : Minor.HasCertificate K := by
  by_cases e : ordinate J K p b = ordinate J K p c
  · by_cases l : Distinguished J K p m (ordinate J K p b)
    · exact (w.shared v q e l).active B F
    exact w.unlisted v h ff (e ▸ l) F (B.off_list v.multi l)
  exact w.different v q e B (F.permit (sub_ne_zero.mpr e))

end
end Tame.Level

end
