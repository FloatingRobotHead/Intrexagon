module

public import Intrexagon.OrdinaryArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j l x y z u v w s L R : ℝ}

theorem OrdArc.earlier (h : OrdArc J K p L t R) (mi : i ∈ Icc L R)
    (a : Earlier J K p .plane i j) : i ≤ j :=
  a.resolve_right fun e => h.off i mi (e.1.resolve_right (by rintro ⟨⟩))

theorem OrdArc.expand (h : OrdArc J K p L t R) {D : Set ℝ} (sub : D ⊆ Icc L R)
    (mx : x ∈ D) (my : y ∈ D) (xy : x < y) (start : ActivePair J K p x y) :
    ∃ i ∈ D, ∃ j ∈ D, i ≤ x ∧ y ≤ j ∧
      (TerminalB J K p .plane D i j ∨ TerminalF J K p .plane D i j) := by
  have stop (s : Run J K p .plane L R) : False := by
    have mb (n) : s.b n ∈ Icc L R := ⟨s.lb n,(s.B n).lt.le.trans (s.dr n)⟩
    have md (n) : s.d n ∈ Icc L R := ⟨(s.lb n).trans (s.B n).lt.le,s.dr n⟩
    exact s.nested h.toTarget h.core.faithful id
      (fun n => h.earlier (mb _) (s.down n).other.1)
      (fun n => h.earlier (md _) (s.up n).more) (fun n => (s.down n).other.2)
  obtain ⟨i,mi,j,mj,e,z⟩ := terminate stop sub mx my
    (start.imp (fun b => ⟨xy,b⟩) (fun f => ⟨sub_lt_sub_left xy _,f⟩))
  exact ⟨i,mi,j,mj,h.earlier (sub mi) e.1,h.earlier (sub my) e.2,z⟩

end
end Tame.Level

end
