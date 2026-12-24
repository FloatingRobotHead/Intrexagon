module

public import Intrexagon.MatchLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def SupportsHigh (J : Camera) (K : Knot) (p k l r : ℝ) (Q : Set ℝ) (s : Bool) :=
  OpenRule J K p k (Ioo l r) Q s ∧
    ∀ i ∈ Ioo l r, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k →
      ¬ LowSafe J K p k (Ioo l r) j s →
        Flat (level J K p k) i ∧ ¬ FlexibleAt J K p k j

theorem OpenRule.flat (u : ∀ s, OpenRule J K p k P Q s)
    (mi : i ∈ P) (mj : j ∈ Q) (b : Bond J K p j i) (e : ordinate J K p i = k) :
    Flat (level J K p k) j ∧ Flat (level J K p k) i := by
  have a : ¬ Far (level J K p k) j i := u true _ mi _ mj b e
  have z : ¬ Far (-(level J K p k)) j i := u false _ mi _ mj b e
  simp only [Far,not_or,plus_neg,minus_neg] at a z
  exact ⟨flat_iff.mpr ⟨a.1,z.1⟩,flat_iff.mpr ⟨z.2,a.2⟩⟩

theorem WingPlan.supports (v : WingPlan J K p k l r Q s)
    (u : OpenRule J K p k (Ioo l r) Q s) : SupportsHigh J K p k l r Q s :=
  ⟨u,fun _ mi _ mj b e n => (n (v _ mi _ mj b e)).elim⟩

theorem SupportsHigh.wide (lr : l < r) (d : Q ⊆ interior D)
    (u : ∀ s, OpenRule J K p k (Ioo l r) D s)
    (avoid : ∀ j ∈ Q, ∀ c ∈ ({l,r} : Set ℝ), Bond J K p j c → ordinate J K p c = k →
      ¬ Stalls (level J K p k) (Ioo l r) s c w) :
    SupportsHigh J K p k l r Q s := by
  have sub := d.trans interior_subset
  refine ⟨(u s).shrink Subset.rfl sub,?_⟩
  intro i mi j mj b e n
  have a := OpenRule.flat u mi (sub mj) b e
  refine ⟨a.2,?_⟩
  intro fr
  obtain ⟨c,mc,g,y⟩ := (u s).wing_stall (w := w) lr (sub mj) (mem_interior_iff_mem_nhds.mp (d mj))
    mi b e a.1 fr n
  exact avoid _ mj _ mc g (g.on.symm.trans (b.on.trans e)) y

theorem SupportsHigh.combine (u : SupportsHigh J K p k l r Q s)
    (v : SupportsHigh J K p k l r D s) : SupportsHigh J K p k l r (Q ∪ D) s :=
  ⟨u.1.combine v.1,fun i mi j m => m.elim (u.2 i mi j) (v.2 i mi j)⟩

theorem PairFrame.not_cut (h : PairFrame f L l r R) (m : j ∈ wings L l r R)
    (n : c ∈ ({l,r} : Set ℝ)) : c ≠ j := by
  have a : c ∈ Icc l r := by
    rcases n with n|n
    · rw [n]; exact left_mem_Icc.mpr h.gap.le
    rw [mem_singleton_iff.mp n]; exact right_mem_Icc.mpr h.gap.le
  rintro rfl
  exact m.elim (fun u => u.2.not_ge a.1) (fun u => u.1.not_ge a.2)

theorem SupportsHigh.joint (u : SupportsHigh J K p k l r (wings L l r R) s)
    (h : PairFrame (Chord.image J K p) L l r R)
    (v : Chosen (layer J k) K p w) : JointPlan J K p k L l r R s := by
  intro i mi j mj b e
  by_cases a : LowSafe J K p k (Ioo l r) j s
  · exact Or.inr a
  left
  obtain ⟨flat,no⟩ := u.2 _ mi _ mj b e a
  have fr := (b.flex e v).resolve_left no
  by_contra n
  obtain ⟨c,mc,out,q,f⟩ := u.1.high mi mj b e n
  have cm := outer_boundary mc out
  have pin := (f.pin (w := w) (continuous_signal (layer J k) K p)
    (q.low.level_iff.mpr (q.on.trans e)) (outer_end h.left h.gap h.right cm)
    (u.1.at_higher q e (Ioo_mem_nhds mi.1 mi.2) flat fr)).1
  have eq := q.same.trans b.same.symm
  apply no (point_flexible v q.low b.low eq (b.on.trans e) _ pin)
  intro z
  exact h.not_cut mj cm (h.inj (h.exterior (closed_wings mc)) (h.pieces.last mj) (Prod.ext z eq))

theorem MiddlePlan.supported (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Chosen (layer J k) K p w)
    (u : SupportsHigh J K p k l r (Ico L l) s)
    (z : SupportsHigh J K p k l r (Ioc r R) s) : MiddlePlan J K p k L l r R :=
  .joint (h.twoRanks live) ((u.combine z).joint h v)

end
end Tame.Level

end
