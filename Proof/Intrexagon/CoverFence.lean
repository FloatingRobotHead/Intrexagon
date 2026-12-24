module

public import Intrexagon.AfterTwins

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {P Q : Set ℝ}

def CoveredSide (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ x y, x < y → Icc x y ⊆ P → ∀ j ∈ Q,
    (∀ i ∈ Icc x y, alt J K p j < alt J K p i) →
    proj J K p j ∉ interior (body J K p x y)

theorem Target.protect_right (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (la : L ≤ a) (al : a ≤ l) (lr : l < r) (rr : r ≤ R)
    (q : StraddleF J K p .plane a r) (n : ordinate J K p r ≠ 0) :
    CoveredSide J K p (Icc l r) (Ioc r R) := by
  intro x y xy sub j mj above
  have h := sub (left_mem_Icc.mpr xy.le)
  have k := sub (right_mem_Icc.mpr xy.le)
  have sep : SeparateLevels J K p .plane r j :=
    fun y => (n (y.1.resolve_right (by intro e; cases e))).elim
  have inc := Icc_subset_Icc (la.trans al) rr
  exact (q.bond.exclusion (q.ordinary n) s.lines s.absent (al.trans h.1) xy k.2 mj.1
    (mj.2.trans_lt w.rp) (w.pl.trans_le (add_le_add_left la _))
    (fun _ m => w.live _ (inc (sub m))) (w.live _ ⟨la.trans (al.trans (lr.trans mj.1).le),mj.2⟩)
      above sep).self_of_nhds

theorem Target.protect_left (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (ll : L ≤ l) (lr : l < r) (rd : r ≤ d) (dr : d ≤ R)
    (q : StraddleB J K p .plane l d) (n : ordinate J K p l ≠ 0) :
    CoveredSide J K p (Icc l r) (Ico L l) := by
  have z := w.back.protect_right s.back (sub_le_sub_left dr _) (sub_le_sub_left rd _)
    (sub_lt_sub_left lr _) (sub_le_sub_left ll _) q.back ((back_ordinate _ _ _ _).trans_ne n)
  intro x y xy sub j mj above
  rw [← back_body,← proj_backwards]
  apply z _ _ (sub_lt_sub_left xy _) _ _ ⟨sub_lt_sub_left mj.2 _,sub_le_sub_left mj.1 _⟩
  · intro i hi
    have y := above (backwards i) (by rw [← back_icc]; exact mem_image_of_mem _ hi)
    change alt J K.back (-p) (backwards j) < alt J K.back (-p) i
    rw [← back_back i,alt,alt,back_ray,back_ray]
    exact y
  intro i hi
  have h := sub (reverse_icc hi)
  change i ∈ Icc (backwards r) (backwards l)
  simpa only [back_back] using (show backwards (backwards i) ∈ Icc (backwards r) (backwards l) from
    ⟨sub_le_sub_left h.2 _,sub_le_sub_left h.1 _⟩)

theorem Covered.protect (q : Covered J K p .plane L l t r R)
    (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (x : ordinate J K p l ≠ 0) (y : ordinate J K p r ≠ 0) :
    CoveredSide J K p (Ioo l r) (wings L l r R) := by
  obtain ⟨a,d,g,rd⟩ := q
  have lr := g.lt.trans g.tr
  have b := w.protect_left s (g.start.trans g.al) lr rd g.dr g.b x
  have e := w.protect_right s g.start g.al lr g.endR g.f y
  intro h k hk sub j mj
  exact mj.elim (b _ _ hk (sub.trans Ioo_subset_Icc_self) _)
    (e _ _ hk (sub.trans Ioo_subset_Icc_self) _)

end
end Tame.Level

end
