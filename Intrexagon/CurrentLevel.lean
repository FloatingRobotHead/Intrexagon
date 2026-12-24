module

public import Intrexagon.EarlyDirection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c i j k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {select : ℝ → ℝ → Prop}

structure Clash (f : ℝ → Strip) (k : ℝ) (P Q : Set ℝ) (i j : ℝ) : Prop where
  first : i ∈ P
  last : j ∈ Q
  bad : Objection f i j
  on : (f i).2.2 = k

theorem Clash.low (x : Clash f k P Q i j) : (f j).2.2 = k := x.bad.on.trans x.on

theorem Clash.otherLow (x : Clash f k P Q i j) (b : Objection f i a) (ma : a ∈ Q) :
    Clash f k P Q i a := ⟨x.first,ma,b,x.on⟩

theorem Clash.otherHigh (x : Clash f k P Q i j) (b : Objection f a j) (ma : a ∈ P) :
    Clash f k P Q a j := ⟨ma,x.last,b,b.on.symm.trans x.low⟩

theorem Clash.old (x : Clash (M ∘ f) k P Q i j) (h : Filtered m M f I P Q V k δ select) :
    Clash f k P Q i j := by
  obtain ⟨u,_,y⟩ := h.old x.first x.last x.bad
  exact ⟨x.first,x.last,y,(congrArg (fun z : Strip => z.2.2) u).symm.trans x.on⟩

theorem Clash.kept (x : Clash (M ∘ f) k P Q i j) (h : Filtered m M f I P Q V k δ select) :
    ¬ select i j := h.removed _ x.first _ x.last x.bad (x.old h).on

abbrev MClash (f : ℝ → Strip) (k L l r R i j : ℝ) :=
  Clash f k (Ioo l r) (wings L l r R) i j

structure Current (J : Camera) (K : Knot) (p k L l r R : ℝ) (f : ℝ → Strip) : Prop where
  ranks : Ranks f (Icc L R) (Ioo l r) (wings L l r R)
  read : ∀ i j, MClash f k L l r R i j →
    f i = Chord.image J K p i ∧ f j = Chord.image J K p j
  ends : ∀ i ∈ ({l,r} : Set ℝ), (f i).2.2 = k → f i = Chord.image J K p i

theorem PairFrame.current (h : PairFrame (Chord.image J K p) L l r R)
    (live : ∀ i ∈ Icc L R, front J K p i) (u : Retains M k) :
    Current J K p k L l r R (M ∘ Chord.image J K p) := by
  have w (i) (e : (M (Chord.image J K p i)).2.2 = k) : M (Chord.image J K p i) =
      Chord.image J K p i := u.fixed _ ((u.iff _).mp e)
  exact ⟨(h.twoRanks live).map M,fun _ _ a => ⟨w _ a.on,w _ a.low⟩,fun i _ => w i⟩

theorem Current.after (h : Current J K p k L l r R f)
    (frame : PairFrame (Chord.image J K p) L l r R)
    (g : Filtered m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ select) :
    Current J K p k L l r R (M ∘ f) := by
  refine ⟨h.ranks.map M,?_,?_⟩
  · intro i j c
    obtain ⟨u,v,_⟩ := g.old c.first c.last c.bad
    obtain ⟨x,y⟩ := h.read _ _ (c.old g)
    exact ⟨u.trans x,v.trans y⟩
  intro i mi e
  have a := frame.joints i mi
  have b : (M ∘ f) i = f i := g.lock (empty_subset _) i a.1 a.2
  rw [b] at e ⊢
  exact h.ends i mi e

end
end Tame.Level

end
