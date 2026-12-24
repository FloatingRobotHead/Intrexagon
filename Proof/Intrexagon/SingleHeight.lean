module

public import Intrexagon.MarkedSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {t a b c d i j k x y z l : ℝ} {m : Mode} {f : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V S : Set ℝ}
variable {duty : ℝ → Option Bool}

abbrev SelectSweep (m : Mode) (M : Strip ≃ₜ Strip) (f : ℝ → Strip)
    (I P Q V : Set ℝ) (k δ : ℝ) (d : ℝ → Option Bool) :=
  JointSweep M f P Q (stopsAt m f I P Q V k δ d) δ

variable (e : SelectSweep m M f I P Q V k δ duty)
include e

theorem SelectSweep.point (mi : i ∈ I) (d : duty i = none) : M (f i) = f i :=
  e.fixed _ (guard_stop mi (by simp [d])) (guard_stop mi (by simp [d]))

theorem SelectSweep.sign (mi : i ∈ I) (d : duty i ≠ some (!s)) :
    0 ≤ weight s * ((M (f i)).2.2 - (f i).2.2) :=
  e.toward s _ (guard_stop mi d)

theorem SelectSweep.follows (u : S ⊆ I)
    (d : ∀ᶠ x in 𝓝 i, x ∈ S → duty x ≠ some (!s)) :
    Follows f (M ∘ f) S i s :=
  d.mono fun _ h m => e.sign (u m) (h m)

theorem SelectSweep.original (mi : i ∈ P) (mj : j ∈ Q)
    (b : Objection (M ∘ f) i j) :
    Objection f i j ∧
      ¬ Drives (stopsAt m f I P Q V k δ duty) (events f (bothTests f P Q)) (f i) (f j) := by
  obtain ⟨l,y⟩ := b
  have x := congrArg Prod.fst y
  simp only [Function.comp_apply,e.horiz,e.height] at l x
  have t : (i,j) ∈ tests f P Q := ⟨mi,mj,l,x⟩
  have a := e.old _ _ (Or.inl t) y
  exact ⟨⟨l,Prod.ext x a.1⟩,a.2⟩

theorem SelectSweep.other (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (z : (f i).2.2 ≠ k) : M (f i) = f i := by
  have c (s : Bool) : f i ∈ stopsAt m f I P Q V k δ duty s :=
    stop_assigned h eq (by simp [atHeight,z])
  exact e.fixed _ (c _) (c _)

theorem SelectSweep.preserves : Preserves m f P Q M := by
  intro i mi j mj l y u
  have c (i j) (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
      (z : ¬ Signed m (f i).2.2) : (M : Strip → Strip) =ᶠ[𝓝 (f i)] id := by
    have w (s : Bool) : stopsAt m f I P Q V k δ duty s ∈ 𝓝 (f i) :=
      stop_unsigned h eq z
    filter_upwards [w true,w false] with x a b using e.fixed _ a b
  have h : (i,j) ∈ bothTests f P Q := Or.inl (Objection.tests ⟨l,y⟩ mi mj)
  exact ⟨c i j h y u,c j i (bothFlip h) y.symm (by rwa [← congrArg Prod.snd y])⟩

theorem SelectSweep.keeps : EqOn M id (planes V ∪ stillSet δ m) := by
  intro x u
  have c (s : Bool) : x ∈ stopsAt m f I P Q V k δ duty s :=
    Or.inl (u.imp_left Or.inl)
  exact e.fixed _ (c _) (c _)

end
end Tame.Level

end
