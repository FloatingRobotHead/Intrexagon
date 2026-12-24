module

public import Intrexagon.FacingSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {I P Q : Set ℝ} {u v : Z}
variable {s : Bool}

def MiddlePlan (J : Camera) (K : Knot) (p k L l r R : ℝ) :=
  ∃ d, DirectLevel J K p (Ioo l r) (wings L l r R) k d

def WingPlan (J : Camera) (K : Knot) (p k l r : ℝ) (Q : Set ℝ) (s : Bool) :=
  ∀ i ∈ Ioo l r, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k →
    LowSafe J K p k (Ioo l r) j s

def JointPlan (J : Camera) (K : Knot) (p k L l r R : ℝ) (s : Bool) :=
  ∀ i ∈ Ioo l r, ∀ j ∈ wings L l r R, Bond J K p j i → ordinate J K p i = k →
    HighSafe J K p k (wings L l r R) i s ∨ LowSafe J K p k (Ioo l r) j s

def threeDirections (l r : ℝ) (u : Bool) (w : Option Bool) (v : Bool) (x : ℝ) :=
  if x < l then some (!u) else if r < x then some (!v) else w

theorem three_left {u v w} (h : i < l) :
    ∀ᶠ x in 𝓝 i, threeDirections l r u w v x = some (!u) := by
  filter_upwards [Iio_mem_nhds h] with x a
  exact ite_eq_left a

theorem three_right {u v w} (lr : l < r) (h : r < i) :
    ∀ᶠ x in 𝓝 i, threeDirections l r u w v x = some (!v) := by
  filter_upwards [Ioi_mem_nhds h] with x a
  rw [threeDirections,ite_eq_right (lr.trans a).not_gt,ite_eq_left (show r < x from a)]

theorem three_in {u v w} (h : i ∈ Ioo l r) :
    ∀ᶠ x in 𝓝 i, threeDirections l r u w v x = w := by
  filter_upwards [Ioo_mem_nhds h.1 h.2] with x a
  rw [threeDirections,ite_eq_right a.1.not_gt,ite_eq_right a.2.not_gt]

theorem LowSafe.alone {d : ℝ → Option Bool} (h : LowSafe J K p k P j s)
    (v : TwoRanks J K p I P Q) (mj : j ∈ Q) (y : ordinate J K p j = k)
    (a : d i = none) (b : ∀ᶠ x in 𝓝 j, d x = some (!s)) :
    DirectedAt (Chord.image J K p) P Q d i j :=
  ⟨s,by simp [a],by simp [b.self_of_nhds],Or.inr ⟨b,h.germ v mj y⟩⟩

theorem MiddlePlan.separate {u v : Bool}
    (z : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (h : WingPlan J K p k l r (Ico L l) u)
    (g : WingPlan J K p k l r (Ioc r R) v) : MiddlePlan J K p k L l r R := by
  refine ⟨threeDirections l r u none v,?_⟩
  intro i mi j mj b e
  have a := (three_in (u := u) (w := none) (v := v) mi).self_of_nhds
  rcases mj with m|m
  · exact (h i mi j m b e).alone z (Or.inl m) (b.on.trans e) a (three_left m.2)
  exact (g i mi j m b e).alone z (Or.inr m) (b.on.trans e) a
    (three_right (mi.1.trans mi.2) m.1)

theorem MiddlePlan.joint (z : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (h : JointPlan J K p k L l r R s) : MiddlePlan J K p k L l r R := by
  refine ⟨threeDirections l r s (some s) s,?_⟩
  intro i mi j mj b e
  have a := three_in (u := s) (w := some s) (v := s) mi
  have c : ∀ᶠ x in 𝓝 j, threeDirections l r s (some s) s x = some (!s) :=
    mj.elim (fun m => three_left m.2) (fun m => three_right (mi.1.trans mi.2) m.1)
  refine ⟨s,by simp [a.self_of_nhds],by simp [c.self_of_nhds],?_⟩
  exact (h _ mi _ mj b e).imp (fun y => ⟨a,y.germ z mi e⟩)
    (fun y => ⟨c,y.germ z mj (b.on.trans e)⟩)

theorem PairFrame.twoRanks (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) :
    TwoRanks J K p (Icc L R) (Ioo l r) (wings L l r R) := by
  refine ⟨h.pieces,live,(h.ranks live Subset.rfl Subset.rfl).2.2,?_⟩
  intro j m c
  have a := closure_minimal Ioo_subset_Icc_self isClosed_Icc c
  exact m.elim (fun u => u.2.not_ge a.1) (fun u => u.1.not_ge a.2)

theorem PairFrame.coordinated (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (w : MissingMiddle J K p m L l r R)
    (plan : ∀ k, Distinguished J K p m k → MiddlePlan J K p k L l r R) :
    SignedMiddle J K p m L l r R := by
  refine (h.twoRanks live).clear ?_ isClosed_empty (fun _ _ _ _ _ _ => ⟨notMem_empty _,notMem_empty _⟩)
  intro k sg
  by_cases d : Distinguished J K p m k
  · exact plan _ d
  refine ⟨fun _ => none,?_⟩
  intro i mi j mj b e
  subst k
  have z := mj.elim (fun q => (w i mi).1 j q) (fun q => (w i mi).2 j q)
  exact (d ⟨sg,.inr (z.extreme b sg)⟩).elim

end
end Tame.Level

end
