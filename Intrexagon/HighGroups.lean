module

public import Intrexagon.ChooseHigher

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def Solo (J : Camera) (K : Knot) (p L b d : ℝ) (m : Mode) :=
  Distinguished J K p m (ordinate J K p b) → CompletePair J K p m d b →
    ∃ s, FinalSign J K p (ordinate J K p b) s b d ∧
      HighCase J K p L b (ordinate J K p b) s

def marked (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ) :=
  {i ∈ conflicts (Chord.image J K p) P Q | Signed m (ordinate J K p i)}

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D Q P S I : Set ℝ}

theorem TerminalB.high_groups (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b)
    (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (sub : S ⊆ marked J K p m P Q)
    (mode : Solo J K p L b d m ∨ ∀ i ∈ S, ordinate J K p i = ordinate J K p b → d ≤ i)
    (tk : Pieces (Chord.image J K p) I P Q) :
    groupSigns (Chord.image J K p) (tests (Chord.image J K p) P Q) S := by
  intro T st con
  rcases T.eq_empty_or_nonempty with rfl|⟨u,mu⟩
  · exact Or.inl (by simp)
  have hi (i) (mi : i ∈ T) := c _ (sub (st mi)).1.1
  have live (i) (mi : i ∈ T) := r.live i ⟨lb.trans (hi _ mi).2.1.le,(hi _ mi).2.2⟩
  have q (j) (mj : j ∈ closure Q) := r.live j
    ⟨(a _ mj).2.1,(a _ mj).2.2.trans (B.lt.le.trans dr)⟩
  have before (x) (mx : x ∈ Q) : x ∈ D ∧ x ∈ Ico L b :=
    ⟨(a _ (subset_closure mx)).1,(a _ (subset_closure mx)).2.1,op _ mx⟩
  have ext (i) (mi : i ∈ T) :=
    B.conflicts r v lb dr before c (sub (st mi)).1 (sub (st mi)).2
  have on := one_value con live ext mu
  have hits : OpenMates J K p b T (closure Q) := by
    intro i mi
    obtain ⟨_,j,mj,h,e⟩ := (sub (st mi)).1
    exact ⟨j,subset_closure mj,op _ mj,q _ (subset_closure mj),live _ mi,e.symm,h⟩
  have sg := (sub (st mu)).2
  have choice : ∃ s, LeftMissing J K p b (ordinate J K p u) s T (closure Q) := by
    by_cases same : ordinate J K p u = ordinate J K p b
    · have dist : Distinguished J K p m (ordinate J K p b) := by
        rw [← same]; exact ⟨sg,Or.inr (ext _ mu)⟩
      have info := fun i (mi : i ∈ T) =>
        And.intro (hi _ mi).1 (And.intro (hi _ mi).2 ((on _ mi).trans same))
      rw [same]
      rcases mode with one|late
      · by_cases full : CompletePair J K p m d b
        · obtain ⟨s,fin,h⟩ := one dist full
          exact B.choose_higher r v lb dr dist full fin h con hits a info
        obtain ⟨s,h⟩ := B.closed_nonfull r v lb dr dist full con hits a info
        exact ⟨s,h.at_left⟩
      obtain ⟨s,h⟩ := B.past (Q := closure Q) con dist.1 (fun _ m => ⟨(a _ m).1,(a _ m).2.2⟩)
        (fun i mi => ⟨(hi _ mi).1,late _ (st mi) ((on _ mi).trans same),live _ mi,
          (on _ mi).trans same⟩)
      exact ⟨s,h.at_left⟩
    obtain ⟨s,h⟩ := B.off v r dr sg (Ne.symm same) con a
      (fun i mi => ⟨(hi _ mi).1,(hi _ mi).2.1,live _ mi,on _ mi⟩)
    exact ⟨s,h.at_left⟩
  obtain ⟨s,h⟩ := choice
  have out (i) (mi : i ∈ T) : i ∉ closure Q := fun e => (hi _ mi).2.1.not_ge (a _ e).2.2
  have safe := fun i (mi : i ∈ T) => tk.safe (out _ mi) (h.safe op live q mi)
  cases s with
  | true => exact Or.inl safe
  | false => exact Or.inr safe

variable {δ : ℝ} {f : ℝ → Strip} {F : Set Strip}

theorem TerminalB.solo_motion (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (tk : Pieces (Chord.image J K p) I P Q) (s : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p m P Q, f i ∉ F)
    (one : Solo J K p L b d m) :
    ∃ M, Partial M f I P Q (marked J K p m P Q) F δ ∧
      (m = .straight → WholeBefore (M ∘ f) P Q) := by
  have g := B.high_groups r v lb dr a op c (Subset.refl _) (Or.inl one) tk
  obtain ⟨M,w⟩ := tk.submotion (S := marked J K p m P Q) s cf pδ
    (fun _ mi => tk.first mi.1.1)
    (fun _ mi => ⟨fun e => (c _ mi.1.1).2.1.not_ge (a _ e).2.2,away _ mi⟩) g
  refine ⟨M,w,?_⟩
  intro straight i mi j mj e
  by_contra! h
  obtain ⟨x,n⟩ := original_error w s tk mi mj h e
  exact n ⟨x,Or.inr straight⟩

end
end Tame.Level

end
