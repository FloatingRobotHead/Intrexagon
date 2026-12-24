module

public import Intrexagon.TwinFlat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a c i j u k x L l r R h : ℝ} {s : Bool} {m : Mode}
  {T P Q : Set ℝ}
variable {f : ℝ → Strip} {F : Set Strip}

theorem PairFrame.ranks (h : PairFrame (Chord.image J K p) L l r R)
    (fronts : ∀ i ∈ Icc L R, front J K p i) (sub : P ⊆ Ioo l r) (out : Q ⊆ wings L l r R) :
    RankSpace J K p (Icc L R) P Q := by
  refine ⟨{h.pieces with first := sub.trans h.pieces.first, last := out.trans h.pieces.last},
    fronts,?_⟩
  intro i mi ci
  exact (closed_wings (closure_mono out ci)).elim
    (fun z => (sub mi).1.not_ge z.2) (fun z => (sub mi).2.not_ge z.1)

theorem PairFrame.signed (h : PairFrame (Chord.image J K p) L l r R)
    (fronts : ∀ i ∈ Icc L R, front J K p i)
    (c : HighChoices J K p m (Ioo l r) (wings L l r R)) :
    SignedMiddle J K p m L l r R :=
  c.clear (h.ranks fronts Subset.rfl Subset.rfl) (no_lower _ _)
    isClosed_empty (fun _ _ _ _ _ _ => ⟨notMem_empty _,notMem_empty _⟩)

theorem PairFrame.aligned (h : PairFrame (Chord.image J K p) L l r R)
    (fronts : ∀ i ∈ Icc L R, front J K p i)
    (side : UniformSide J K p s (Icc L R))
    (flat : FlatErrors J K p (Ioo l r) (wings L l r R))
    (off : m = .straight → HighChoices J K p .straight (trimmed J K p (Ioo l r))
      (trimmed J K p (wings L l r R))) :
    SignedMiddle J K p m L l r R := by
  have a := Aligned.plain (no_lower _ _) fronts (fun _ u => uniform_ordinate (side _ u) (fronts _ u))
  refine a.clear h.pieces (fun _ _ sub z => (h.thin z).mono sub) ?_ flat ?_
    isClosed_empty (fun _ _ _ _ _ => ⟨notMem_empty _,fun _ => notMem_empty _⟩)
  · intro e f u F cf _ out
    exact (off e).clear (h.ranks fronts (fun _ x => x.1) (fun _ x => x.1)) u cf out
  intro j mj cj
  have z := closure_minimal Ioo_subset_Icc_self isClosed_Icc cj
  exact mj.elim (fun u => u.2.not_ge z.1) (fun u => u.1.not_ge z.2)

theorem Twins.signed (w : Twins J K p m L l t r R) (sp : Split J K p) :
    SignedMiddle J K p m L l r R := by
  have h := w.st.pair w.sur sp w.ll (w.lt.trans w.tr) w.rr
  by_cases one : t ∈ bothSet (signal J K p)
  · exact h.signed w.st.live (fun _ e c _ s => w.choose Subset.rfl Subset.rfl s (fun _ => one) e c)
  obtain ⟨s,side⟩ := w.st.toClearArc.one_sign w.st.share one
  apply h.aligned w.st.live side (w.flat side)
  rintro rfl T err con k sg y
  rcases T.eq_empty_or_nonempty with rfl|⟨i,u⟩
  · simp [chosenSign]
  exact w.choose (P := trimmed J K p (Ioo l r)) (Q := trimmed J K p (wings L l r R))
    (fun _ z => z.1) (fun _ z => z.1) sg
    (fun e => ((err u).1.2 ((y _ u).trans e)).elim) err con y

theorem Twins.inward (w : Twins J K p m L l t r R) (sp : Split J K p) (dust : Dust J K p m) :
    Inward J K p L l t r R :=
  (w.signed sp).finish (upper_twins w.st.toTarget w.sur w.noF w.noB w.ll.le w.lt w.tr w.rr.le
    w.left w.right) w.st.toTarget w.sur sp dust w.ll w.lt w.tr w.rr
    (FinishMiddle.on_line (w.left.on w.st.v) (by simpa only [back_ordinate] using w.right.on w.st.v.back))

end
end Tame.Level

end
