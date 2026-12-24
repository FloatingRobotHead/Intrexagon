module

public import Intrexagon.ReadingCurrent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a i j k x z : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q D : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}

def ReadsSide (J : Camera) (K : Knot) (p k : ℝ) (f : ℝ → Strip) (D : Set ℝ)
    (i : ℝ) (s : Bool) :=
  ¬ Facing (orients (!s) (level J K p k)) D i → Leans f k D i s

theorem Retains.reads (h : Retains M k) (v : front J K p i) :
    ReadsSide J K p k (M ∘ Chord.image J K p) D i s :=
  fun a => by simpa using h.negative v a

theorem ReadsSide.follow (u : ReadsSide J K p k f D i s) (a : Follows f g D i s) :
    ReadsSide J K p k g D i s := fun h => (u h).follows a

theorem ReadsSide.up (u : ReadsSide J K p k f D i s) (n : ¬ Minus (orients s (level J K p k)) i) :
    Leans f k D i s :=
  u fun h => n (by simpa only [orients_not,plus_neg] using h.plus)

theorem ReadsSide.down (u : ReadsSide J K p k f D i (!s)) (n : ¬ Plus (orients s (level J K p k)) i) :
    Leans f k D i (!s) :=
  u fun h => n (by simpa using h.plus)

theorem ReadsSide.both (u : ReadsSide J K p k f P i s)
    (v : ReadsSide J K p k f Q j (!s)) (z : ¬ Access J K p k s j i) :
    Leans f k P i s ∧ Leans f k Q j (!s) :=
  ⟨u.up (not_or.mp z).2,v.down (not_or.mp z).1⟩

theorem SelectSweep.read (e : SelectSweep m M f I P Q V k δ duty)
    (u : ReadsSide J K p k f D i s) (sub : D ⊆ I)
    (ok : ∀ᶠ x in 𝓝 i, x ∈ D → duty x ≠ some (!s)) :
    ReadsSide J K p k (M ∘ f) D i s := u.follow (e.follows sub ok)

theorem SelectSweep.dormant (e : SelectSweep m M f I P Q V k δ duty)
    (u : ReadsSide J K p k f D i s) (sub : D ⊆ I)
    (ok : ∀ᶠ x in 𝓝 i, x ∈ D → duty x = none) :
    ReadsSide J K p k (M ∘ f) D i s :=
  e.read u sub (ok.mono fun _ h a => by simp [h a])

theorem SelectSweep.protected (e : SelectSweep m M f I P Q V k δ duty)
    (u : ReadsSide J K p k f D i s) (sub : D ⊆ I) (ok : ∀ x ∈ D, duty x = none) :
    ReadsSide J K p k (M ∘ f) D i s := e.dormant u sub (Eventually.of_forall ok)

end
end Tame.Level

end
