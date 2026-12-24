module

public import Intrexagon.OrdinaryLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j L R : ℝ}

structure OrdinaryBase (J : Camera) (K : Knot) (p : ℝ) : Prop extends OrdinaryLaws J K p where
  absent : ¬ Minor.HasCertificate K

theorem Survey.base (h : Survey J K p t .plane) : OrdinaryBase J K p :=
  ⟨(h.reg.lines h.list).ordinary,h.absent⟩

theorem OrdinaryBase.back (v : OrdinaryBase J K p) : OrdinaryBase J K.back (-p) :=
  ⟨v.lines.back.ordinary,fun z => v.absent z.back⟩

theorem OrdinaryBase.guard (v : OrdinaryBase J K p) (r : Target J K p L t R)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dr : d ≤ R)
    (f : Bond J K p a c) (g : Bond J K p d b) (nz : ordinate J K p c ≠ 0)
    (F : OrdinaryFull J K p a c) (G : OrdinaryFull J K p d b) : False := by
  have w := r.interlace la ab bc cd dr f g
  have off : ¬ Distinguished J K p .plane (ordinate J K p c) :=
    fun h => nz (h.1.resolve_right (by rintro ⟨⟩))
  apply v.absent
  rcases eq_or_ne (proj J K p b) (proj J K p c) with e|n
  · exact v.lines.fourfold w e off F G
  exact w.apart v.lines n off F G

end
end Tame.Level

end
