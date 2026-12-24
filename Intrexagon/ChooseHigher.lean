module

public import Intrexagon.FullHinge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def HighCase (J : Camera) (K : Knot) (p L b k : ℝ) (s : Bool) :=
  Left (orients s (level J K p k)) b →
    Right (orients (!s) (level J K p k)) b ∧ ∃ a ∈ Ico L b, Bond J K p a b

variable {a b c d p t k i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {T D Q : Set ℝ} {s : Bool}

theorem OpenMates.left_missing (e : OpenMates J K p b T Q)
    (before : ∀ j ∈ Q, j ≤ b)
    (miss : Left (orients s (level J K p k)) b → b ∈ Q → ∀ i ∈ T, ¬ Bond J K p b i)
    (h : ∀ i ∈ T, ∀ j ∈ Q, j < b → Bond J K p j i → ¬ Access J K p k s j i) :
    LeftMissing J K p b k s T Q := by
  intro i mi j mj f
  obtain ⟨x,mx,xb,g⟩ := e i mi
  refine ⟨(not_or.mp (h _ mi _ mx xb g)).2,?_⟩
  rcases (before j mj).lt_or_eq with u|rfl
  · exact Or.inl (not_or.mp (h _ mi _ mj u f)).1
  exact Or.inr ⟨rfl,fun l => miss l mj i mi f⟩

theorem TerminalB.choose_higher (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (full : CompletePair J K p m d b)
    (fin : FinalSign J K p (ordinate J K p b) s b d)
    (mode : HighCase J K p L b (ordinate J K p b) s)
    (con : IsPreconnected T) (hits : OpenMates J K p b T Q)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Icc L b)
    (c : ∀ i ∈ T, i ∈ D ∧ i ∈ Ioc b R ∧ ordinate J K p i = ordinate J K p b) :
    ∃ z, LeftMissing J K p b (ordinate J K p b) z T Q := by
  have on := fun i u => (c i u).2.2
  have before := fun j mj => (a j mj).2.2
  rcases terminal_split con sg.1 on d with through|past
  · by_cases ok : Left (orients s (level J K p (ordinate J K p b))) b →
        b ∈ Q → ∀ h ∈ T, ¬ Bond J K p b h
    · refine ⟨s,hits.left_missing before ok ?_⟩
      intro i mi j mj jb
      obtain ⟨u,⟨bi,ir⟩,y⟩ := c _ mi
      exact B.through_full r v dr sg full fin _ (a _ mj).1 _ u
        (a _ mj).2.1 jb bi ir (through _ mi) y
    push Not at ok
    obtain ⟨l,mb,h,mh,hg⟩ := ok
    obtain ⟨n,x,⟨lx,xb⟩,fx⟩ := mode l
    obtain ⟨u,⟨bh,hr⟩,y⟩ := c _ mh
    have hd : h < d := lt_of_not_ge fun dh =>
      B.on_last r lb dr (a _ mb).1 u le_rfl dh hr (through _ mh) sg.1 fin hg (Or.inl l.plus)
    obtain ⟨no,noPos⟩ := B.hinge r v lx dr sg xb bh hd fx hg l n fin
    have early (i) (mi : i ∈ T) : i < d := by
      by_contra! di
      have dh : Earlier J K p m d h :=
        (show Earlier J K p m d i from Or.inl di).trans (common_earlier con sg.1 on mi mh)
      obtain ⟨w,mw,pos⟩ := (fin.retarget (through _ mh) dh y B.active.bond.on
        (r.walk (lb.trans B.lt.le) hr) (r.walk (lb.trans bh.le) dr)).occurs
      exact pos.not_ge (noPos _ mw)
    refine ⟨!s,hits.left_missing before (fun f => (no f).elim) ?_⟩
    intro i mi j mj jb f z
    obtain ⟨w,mw,pos⟩ := n d B.lt
    have same := (r.interlace (a _ mj).2.1 jb (c _ mi).2.1.1 (early i mi) dr f
      B.active.bond).shared v.reg v.levels.1 (on i mi).symm sg
    exact v.absent (same.occurs full z mw pos)
  obtain ⟨z,g⟩ := B.past (k := ordinate J K p b) con sg.1
    (fun x mx => ⟨(a x mx).1,before x mx⟩) (by
      intro i mi
      have di : d ≤ i := le_of_not_gt fun e => past i mi (Or.inl e.le)
      exact ⟨(c _ mi).1,di,r.live _ ⟨lb.trans (B.lt.le.trans di),(c _ mi).2.1.2⟩,on i mi⟩)
  exact ⟨z,g.at_left⟩

end
end Tame.Level

end
