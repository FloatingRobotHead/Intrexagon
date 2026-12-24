module

public import Intrexagon.OffsetSheet
public import Intrexagon.PartialOrderMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord Flow Turn Stack
noncomputable section

def MoveLeft (f : ℝ → Strip) (L l t : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
    (∀ x : Strip, 0 ≤ x.1 → M x = x) ∧ EitherOrder (M ∘ f) (Icc L l) (Icc l t)

def MoveRight (f : ℝ → Strip) (t r R : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
    (∀ x : Strip, x.1 ≤ 0 → M x = x) ∧ EitherOrder (M ∘ f) (Icc t r) (Icc r R)

variable {J : Camera} {K : Knot} {p L t R ε b : ℝ} {m : Mode} {f : ℝ → Strip}

theorem OrderedSides.use_left (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f)
    (cut : FreeCut J K p L b t) : MoveLeft f L b t := by
  intro δ pos
  have tk := s.track v
  have h : Pieces (Chord.image J K p) (Icc L t) (Icc L b) (Icc b t) :=
    ⟨isCompact_Icc,tk.cont.mono tk.left,tk.inj.mono tk.left,cut.left,cut.right⟩
  have out (i) (m : i ∈ conflicts (Chord.image J K p) (Icc L b) (Icc b t)) :
      i ∉ closure (Icc b t) ∧ f i ∉ {x | 0 ≤ x.1} :=
    ⟨fun a => (cut.conflict m).1.not_ge (isClosed_Icc.closure_subset a).1,
      (d.split.below i ⟨m.1.1,m.1.2.trans_lt cut.bc⟩).not_ge⟩
  obtain ⟨M,ap,sm,fx,_,o⟩ := h.before d.left (isClosed_le continuous_const continuous_fst)
    pos out cut.can
  exact ⟨M,ap,sm,fun _ m => fx m,Or.inl o⟩

theorem OrderedSides.use_right (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f)
    (cut : FreeCut J K p t b R) : MoveRight f t b R := by
  intro δ pos
  let k := shifted J K p t R ε
  have tk := s.shift_track v d.sign
  have h : Pieces k (Icc t R) (Icc t b) (Icc b R) :=
    ⟨isCompact_Icc,tk.cont.mono tk.right,tk.inj.mono tk.right,cut.left,cut.right⟩
  have out (i) (m : i ∈ conflicts k (Icc t b) (Icc b R)) :
      i ∉ closure (Icc b R) ∧ f i ∉ {x | x.1 ≤ 0} := by
    have a := s.faults_before d.sign cut.ab cut.bc m
    refine ⟨fun q => (cut.conflict a).1.not_ge (isClosed_Icc.closure_subset q).1,?_⟩
    obtain ⟨mi,j,mj,z,e⟩ := m
    have lt := (d.right.before (cut.right mj) (cut.left mi) e.symm).mpr z
    exact ((d.split.above j ⟨cut.ab.trans_le mj.1,mj.2⟩).trans lt).not_ge
  obtain ⟨M,ap,sm,fx,_,o⟩ := h.before d.right (isClosed_le continuous_fst continuous_const)
    pos out (s.shifted_clearable v d.sign cut)
  exact ⟨M,ap,sm,fun _ m => fx m,Or.inl o⟩

end
end Tame.Level

end
