module

public import Intrexagon.TerminalOff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t k i j x L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D : Set ℝ}
  {s : Bool} {g : ℝ → ℝ}

theorem orients_not (s : Bool) (g : ℝ → ℝ) : orients (!s) g = -orients s g := by
  cases s <;> simp [orients]

theorem earlier_ne (z : Earlier J K p m c d) (on : ordinate J K p c = k)
    (f : ∀ i ∈ Icc d c, front J K p i) (nz : level J K p k i ≠ 0)
    (ic : i < c) : i < d := by
  by_contra a
  have di := le_of_not_gt a
  exact nz ((f _ ⟨di,ic.le⟩).level_iff.mpr ((BlockLE.const z (di.trans_lt ic)).2 _
    ⟨di,ic.le⟩ |>.trans on))

theorem FinalSign.retarget (z : FinalSign J K p k s b d)
    (cd : Earlier J K p m c d) (dc : Earlier J K p m d c)
    (yc : ordinate J K p c = k) (yd : ordinate J K p d = k)
    (f : ∀ i ∈ Icc d c, front J K p i) (g : ∀ i ∈ Icc c d, front J K p i) :
    FinalSign J K p k s b c := by
  apply SameGap.initial (x := (backwards d,backwards b)) (y := (backwards c,backwards b))
    _ z
  intro u n
  have nz : level J K p k (backwards u) ≠ 0 := by
    intro eq
    apply n
    apply (orients_zero _ _ _).mpr
    unfold level at eq
    rw [← back_signal _ K p (backwards u),back_back] at eq
    exact eq
  have e (i) : backwards i < u ↔ backwards u < i := sub_lt_comm
  exact and_congr_left' ((e d).trans ((Iff.intro
    (earlier_ne dc yd g nz) (earlier_ne cd yc f nz)).trans (e c).symm))

theorem common_earlier (con : IsPreconnected T)
    (sg : Signed m k) (on : ∀ i ∈ T, ordinate J K p i = k)
    (mi : i ∈ T) (mj : j ∈ T) : Earlier J K p m i j := by
  right
  rw [on _ mi]
  exact ⟨sg,fun _ u => on _ (con.ordConnected.out mj mi u)⟩

theorem terminal_split (con : IsPreconnected T)
    (sg : Signed m k) (on : ∀ i ∈ T, ordinate J K p i = k) (d : ℝ) :
    (∀ i ∈ T, Earlier J K p m i d) ∨ (∀ i ∈ T, ¬ Earlier J K p m i d) := by
  by_cases f : ∃ i ∈ T, Earlier J K p m i d
  · obtain ⟨i,mi,s⟩ := f
    exact Or.inl fun j mj => (common_earlier con sg on mj mi).trans s
  exact Or.inr (by simpa using f)

theorem TerminalB.on_last (g : TerminalB J K p m D b d)
    (r : Target J K p L t R) (lb : L ≤ b) (dr : d ≤ R)
    (ma : a ∈ D) (mc : c ∈ D) (ab : a ≤ b) (dc : d ≤ c) (cr : c ≤ R)
    (through : Earlier J K p m c d) (sg : Signed m (ordinate J K p b))
    (z : FinalSign J K p (ordinate J K p b) s b d) (f : Bond J K p a c) :
    ¬ Access J K p (ordinate J K p b) s a c := by
  have y := (BlockLE.link through dc).symm.trans g.active.bond.on
  exact g.after ma mc ab dc sg y (z.retarget through (Or.inl dc) y g.active.bond.on
    (r.walk (lb.trans g.lt.le) cr) (r.walk (lb.trans (g.lt.le.trans dc)) dr)) f

end
end Tame.Level

end
