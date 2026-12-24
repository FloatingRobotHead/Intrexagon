module

public import Intrexagon.HalfTypes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

inductive LeftGuard (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t : ℝ) : Prop
  | lower {a} : a ∈ Ico L l → TerminalF J K p m (Icc L t) a l → LeftGuard J K p m L l t
  | upper {d} : NoLower J K p L t → d ∈ Ioc l t → TerminalB J K p m (Icc L t) l d →
      LeftGuard J K p m L l t
  | single {d} : FlatLower J K p L t → OneSide (signal J K p) L t →
      d ∈ Ioo l t → TerminalB J K p m (Ico L t) l d → LeftGuard J K p m L l t
  | ordinary : m = .plane → OrdinaryCut J K p L l t → LeftGuard J K p m L l t

inductive RightGuard (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (t r R : ℝ) : Prop
  | lower {d} : NoHigher J K.back (-p) (backwards R) (backwards t) →
      d ∈ Ioc r R → TerminalB J K p m (Icc t R) r d → RightGuard J K p m t r R
  | upper {a} : a ∈ Ico t r → TerminalF J K p m (Icc t R) a r → RightGuard J K p m t r R
  | ordinary : m = .plane → OrdinaryCut J K p t r R → RightGuard J K p m t r R

def LeftGuards (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ LeftGuard J K p m L l t

def RightGuards (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (t R : ℝ) :=
  ∃ᶠ r in 𝓝[>] t, r ∈ Ioo t R ∧ RightGuard J K p m t r R

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode}

theorem LowerCuts.left (h : LowerCuts J K p m L t) : LeftGuards J K p m L t := by
  unfold LowerCuts at h
  apply h.mono
  rintro l ⟨ml,a,ma,f⟩
  exact ⟨ml,.lower ma f⟩

theorem UpperCuts.left (h : UpperCuts J K p m L t) (n : NoLower J K p L t) :
    LeftGuards J K p m L t := by
  unfold UpperCuts at h
  apply h.mono
  rintro l ⟨ml,d,md,b⟩
  exact ⟨ml,.upper n md b⟩

theorem OpenUpper.single (h : OpenUpper J K p m L t)
    (q : FlatLower J K p L t ∧ OneSide (signal J K p) L t) :
    LeftGuards J K p m L t := by
  unfold OpenUpper at h
  apply h.mono
  rintro l ⟨ml,d,md,b⟩
  exact ⟨ml,.single q.1 q.2 md b⟩

theorem lower_right (h : LowerCuts J K.back (-p) m (backwards R) (backwards t))
    (n : NoHigher J K.back (-p) (backwards R) (backwards t)) :
    RightGuards J K p m t R := by
  have z := (back_nhds (backwards t)).2
  rw [back_back] at z
  apply z.frequently
  unfold LowerCuts at h
  apply h.mono
  rintro l ⟨⟨rl,lt⟩,a,⟨ra,al⟩,f⟩
  have w := f.back
  rw [back_twice,neg_neg,Stack.back_icc] at w
  exact ⟨⟨lt_sub_comm.mp lt,sub_lt_comm.mp rl⟩,
    .lower n ⟨back_order al,sub_le_comm.mp ra⟩ w⟩

theorem upper_right (h : UpperCuts J K.back (-p) m (backwards R) (backwards t)) :
    RightGuards J K p m t R := by
  have z := (back_nhds (backwards t)).2
  rw [back_back] at z
  apply z.frequently
  unfold UpperCuts at h
  apply h.mono
  rintro l ⟨⟨rl,lt⟩,d,⟨ld,dt⟩,b⟩
  have w := b.back
  rw [back_twice,neg_neg,Stack.back_icc] at w
  exact ⟨⟨lt_sub_comm.mp lt,sub_lt_comm.mp rl⟩,
    .upper ⟨le_sub_comm.mp dt,back_order ld⟩ w⟩

theorem LeftType.guards (h : LeftType J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[<] t)) (low : NoHigher J K p L t)
    (recurs : Recurrent J K p m t) : LeftGuards J K p m L t := by
  rcases recurs.cuts r v dc no reg low with l|l
  · rcases h with n|f|a|⟨g,i,mi,b,w⟩
    · exact (l.close (n.free m)).left n
    · exact l.single f
    · exact (low.cut_live r v reg a m).left
    exact (low.cut_mixed r v reg mi b w g m).left
  exact l.left

theorem RightType.guards (h : RightType J K p t R) (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[>] t)) (recurs : Recurrent J K.back (-p) m (backwards t)) :
    RightGuards J K p m t R := by
  rcases h with up|low
  · exact upper_right ((s.endFree_right v).cuts v.back reg.back_right s.toTarget.back.lt
      s.shared_right (up.back v))
  rcases recurs.cuts s.toTarget.back v.back dc.back (fun x => no x.back) reg.back_right low with a|a
  · exact upper_right (a.close (s.endFree_right v))
  exact lower_right a low

end
end Tame.Level

end
