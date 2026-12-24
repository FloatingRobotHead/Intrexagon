module

public import Intrexagon.CoverSigned

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {v : Z}

theorem Covered.coincide (q : Covered J K p .plane L l t r R)
    (v : Survey J K p t .plane) (z : Target J K p L t R)
    (n : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    proj J K p l = proj J K p r := by
  obtain ⟨a,d,g,rd⟩ := q
  rcases g.al.eq_or_lt with e|al
  · exact e ▸ g.f.bond.same
  rcases rd.eq_or_lt with e|rd
  · rw [e]
    exact g.b.bond.same.symm
  have lr := g.lt.trans g.tr
  rcases n with x|y
  · exact ((z.guarded_rev v g.start al lr rd g.dr g.f).weak g.b.bond (g.b.ordinary x)).elim
  exact ((z.guarded v g.start al lr rd g.dr g.b).weak g.f.bond (g.f.ordinary y)).elim

theorem Covered.same_level (q : Covered J K p .plane L l t r R)
    (v : Survey J K p t .plane) (z : Target J K p L t R) :
    ordinate J K p l = 0 ↔ ordinate J K p r = 0 := by
  constructor
  · intro a
    by_contra n
    exact n ((congrArg Prod.snd (q.coincide v z (.inr n))).symm.trans a)
  intro a
  by_contra n
  exact n ((congrArg Prod.snd (q.coincide v z (.inl n))).trans a)

theorem covering : CoverMove := by
  intro J K p t m L l r R v z ll rr q
  apply q.same_kind v z.toTarget ll rr
  rintro rfl
  exact q.same_level v.sur z.toTarget

theorem after_cover (short : ShortMove) (upper : UpperMove) : ThreeCases :=
  ⟨covering,short,upper⟩

end
end Tame.Level

end
