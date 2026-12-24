module

public import Intrexagon.TrimOrders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b d t A C L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {s : Bool}

theorem OneSide.sign (h : OneSide (signal J K p) A C) :
    ∃ s, UniformSide J K p s (Ico A C) := by
  rcases h with y|y
  · exact ⟨true,by simpa [UniformSide,orients,level_zero] using y⟩
  exact ⟨false,by simpa [UniformSide,orients,level_zero] using y⟩

theorem OrderedSides.sign (r : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0) :
    ∃ s, ε = weight s ∧ UniformSide J K p s (Icc L R) := by
  rcases sig with ⟨z,_⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact (ne z).elim
  · exact ⟨true,rfl,fun _ mi a => h ((r.share _ mi).2 (by simpa [level_zero,orients] using a))⟩
  exact ⟨false,rfl,fun _ mi a => h ((r.share _ mi).1 (by simpa [level_zero,orients] using a))⟩

theorem UniformSide.turn (h : UniformSide J K p s (Icc A C)) :
    UniformSide J K.back (-p) s (Icc (backwards C) (backwards A)) := by
  intro i mi z
  apply h _ (reverse_icc mi)
  rw [level_zero] at z ⊢
  cases s with
  | true => simpa [back_twice,orients] using back_minus z
  | false =>
    have v := back_plus ((minus_neg _ _).mp z)
    apply (minus_neg _ _).mpr
    simpa only [back_twice,neg_neg] using v

theorem unturn_flat (h : Flat (level J K.back (-p) 0) (backwards i)) :
    Flat (level J K p 0) i := by
  rw [level_zero] at h ⊢
  simpa only [back_twice,neg_neg,back_back] using h.back

theorem TerminalB.flat_interval (B : TerminalB J K p m (Icc A C) b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (one : UniformSide J K p s (Icc A C)) :
    FlatErrors J K p (Ioc b C) (Ico A b) := by
  intro j mj i mi pair y
  exact B.flat_offender r v (la.trans mj.1) mj.2 mi.1 (dc.trans cr)
    ⟨mj.1,(mj.2.trans mi.1).le.trans mi.2⟩ ⟨ab.trans mi.1.le,mi.2⟩
    (fun _ m => one _ ⟨mj.1.trans m.1,m.2.le.trans (max_le mi.2 dc)⟩) pair y

theorem TerminalF.flat_interval (B : TerminalF J K p m (Icc A C) a b)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (aa : A ≤ a) (bc : b ≤ C) (cr : C ≤ R)
    (one : UniformSide J K p s (Icc A C)) :
    FlatErrors J K p (Ico A b) (Ioc b C) := by
  have g := B.back_interval.flat_interval r.back v.back (back_order.antitone cr)
    (back_order.antitone bc) (back_order.antitone aa) (back_order.antitone la) one.turn
  intro j mj i mi pair y
  exact unturn_flat (g _ (back_order.mapsTo_Ioc mj) _
    (back_order.mapsTo_Ico mi) pair.back ((back_ordinate _ _ _ _).trans y))

end
end Tame.Level

end
