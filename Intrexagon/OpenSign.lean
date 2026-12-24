module

public import Intrexagon.ThroughSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ} {s : Bool}

theorem TerminalB.last_sign (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (dr : d ≤ R)
    (sg : Signed m (ordinate J K p b))
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (n : ¬ CompletePair J K p m d b)
    (fin : FinalSign J K p (ordinate J K p b) s b d)
    (ma : a ∈ D) (mc : c ∈ D) (la : L ≤ a) (ab : a < b)
    (bc : b < c) (cr : c ≤ R)
    (cd : Earlier J K p m c d) (dc : Earlier J K p m d c)
    (y : ordinate J K p c = ordinate J K p b) (o : Bond J K p a c) :
    ¬ Access J K p (ordinate J K p b) s a c := by
  have last := fin.retarget cd dc y B.active.bond.on
    (r.walk (la.trans (ab.trans B.lt).le) cr) (r.walk (la.trans (ab.trans bc).le) dr)
  exact fun h => B.extra ma mc ab bc dc (r.walk la (B.lt.le.trans dr)) nf
    (fun f => n (Or.inr ⟨sg,f⟩)) ((last.extend ab.le).force sg o y h)

theorem TerminalB.early_sign (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (init : Initial (orients s (level J K p (ordinate J K p b))) b d)
    (has : Access J K p (ordinate J K p b) s d b)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (y : ordinate J K p c = ordinate J K p b) (o : Bond J K p a c) :
    ¬ Access J K p (ordinate J K p b) s a c :=
  fun e => v.absent (((r.interlace la ab bc cd dr o B.active.bond).shared v.reg v.levels.1
    y.symm sg).initial init has e)

end
end Tame.Level

end
