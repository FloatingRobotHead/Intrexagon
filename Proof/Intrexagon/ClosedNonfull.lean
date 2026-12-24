module

public import Intrexagon.GapOrdered

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t k i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {T D Q : Set ℝ} {s : Bool}

def OpenMates (J : Camera) (K : Knot) (p b : ℝ) (T Q : Set ℝ) : Prop :=
  ∀ i ∈ T, ∃ j ∈ Q, j < b ∧ Bond J K p j i

theorem OpenMates.close (e : OpenMates J K p b T Q)
    (before : ∀ j ∈ Q, j ≤ b) (miss : ¬ Plus (orients s (level J K p k)) b)
    (h : ∀ i ∈ T, ∀ j ∈ Q, j < b → Bond J K p j i → ¬ Access J K p k s j i) :
    MissingSign J K p k s T Q := by
  intro i mi j mj f
  rcases (before j mj).lt_or_eq with u|rfl
  · exact h i mi j mj u f
  obtain ⟨x,mx,xb,g⟩ := e _ mi
  exact fun a => a.elim miss (fun z => h _ mi _ mx xb g (Or.inr z))

theorem TerminalB.closed_nonfull (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (n : ¬ CompletePair J K p m d b)
    (con : IsPreconnected T) (hits : OpenMates J K p b T Q)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Icc L b)
    (c : ∀ i ∈ T, i ∈ D ∧ i ∈ Ioc b R ∧ ordinate J K p i = ordinate J K p b) :
    ∃ s, MissingSign J K p (ordinate J K p b) s T Q := by
  have on := fun i u => (c i u).2.2
  have before := fun j mj => (a j mj).2.2
  rcases terminal_split con sg.1 on d with through|past
  · have act := B.active.act rfl sg.1
    obtain ⟨s,init,f,miss⟩ := active_side act (fun z => n (Or.inr ⟨sg.1,z⟩))
    by_cases z : FinalSign J K p (ordinate J K p b) s b d ∨
        Flat (level J K p (ordinate J K p b)) b
    · refine ⟨s,hits.close before miss ?_⟩
      intro i mi j mj jb
      obtain ⟨u,⟨bi,ir⟩,y⟩ := c _ mi
      exact B.through_initial r v dr sg init f z _ (a _ mj).1 _ u
        (a _ mj).2.1 jb bi ir (through _ mi) y
    by_cases last : ∃ i ∈ T, Earlier J K p m d i
    · obtain ⟨k,mk,dk⟩ := last
      obtain ⟨w,fin⟩ := final_exists act.gap
      have ne : w ≠ s := by rintro rfl; exact z (Or.inl fin)
      have eq : w = !s := by cases w <;> cases s <;> first | rfl | exact (ne rfl).elim
      subst w
      refine ⟨!s,?_⟩
      intro i mi j mj
      obtain ⟨m,l,h⟩ := a _ mj
      obtain ⟨u,⟨y,e⟩,q⟩ := c _ mi
      have di := dk.trans (common_earlier con sg.1 on mk mi)
      rcases h.lt_or_eq with jb|rfl
      · exact B.last_sign r dr sg.1 (not_or.mp z).2 n fin m u l jb y e (through _ mi) di q
      rcases lt_or_ge i d with id'|dle
      · exact fun g => (B.no_high r v lb dr sg init miss (not_or.mp z).2 fin y id' di g).elim
      exact B.on_last r lb dr m u le_rfl dle e (through _ mi) sg.1 fin
    refine ⟨s,hits.close before miss ?_⟩
    intro i mi j mj jb
    have id' : i < d := lt_of_not_ge fun e => last ⟨i,mi,Or.inl e⟩
    exact B.early_sign r v dr sg init f (a _ mj).2.1 jb (c _ mi).2.1.1 id' (on i mi)
  apply B.past con sg.1 (fun _ y => ⟨(a _ y).1,(a _ y).2.2⟩)
  intro i mi
  have di : d ≤ i := le_of_not_gt fun e => past i mi (Or.inl e.le)
  exact ⟨(c _ mi).1,di,r.live _ ⟨lb.trans (B.lt.le.trans di),(c _ mi).2.1.2⟩,on i mi⟩

end
end Tame.Level

end
