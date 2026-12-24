module

public import Intrexagon.Relations

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
noncomputable section

def minors (R : Rows) :=
  (base R,-m R 0 3 4 5,m R 0 1 3 4,-m R 2 3 4 5,
    -m R 1 2 3 5,m R 1 2 4 5,m R 1 2 3 4,-m R 0 2 3 5,-m R 0 1 2 5)

theorem test_expansion {R : Rows} {a e L s t q r u v : ℝ} (ε : ℝ)
    (eq : minors R = (a,e,L,s,t,q,r,u,v))
    (ha : 0 < ε*a) (he : 0 < ε*e)
    (hl : 0 < ε*L) (hs : 0 < ε*s) (ht : 0 < ε*t) (hq : 0 < ε*q)
    (hr : 0 < ε*r) (hu : 0 < ε*u) (hv : 0 < ε*v) : Test R := by
  simp only [minors,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  have ok {b : ℝ} (h : 0 < ε*b) : 0 < base R * b := by
    have pos := mul_pos ha h
    rw [mul_mul_mul_comm] at pos
    exact pos_of_mul_pos_right pos (mul_self_nonneg _)
  exact (complete_signs (right_ne_zero_of_mul ha.ne') (ok he) (ok hl) (ok hs) (ok ht)
    (ok hq) (ok hr) (ok hu) (ok hv)).1

end
end Tame.Minor

end
