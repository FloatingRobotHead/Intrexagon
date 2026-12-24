module

public import Intrexagon.UseFreeCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord Flow Turn Stack
noncomputable section

def RegularLevels (J : Camera) (K : Knot) (p : ℝ) (f : Filter ℝ) : Prop :=
  ∃ᶠ b in f, ordinate J K p b ∉ extrema (ordinate J K p)

variable {J : Camera} {K : Knot} {p t L R a b c : ℝ} {m : Mode}

theorem OrderedSides.shrink (s : OrderedSides J K p m L t R)
    (l : a ∈ Ico L t) (r : b ∈ Ioc t R) : OrderedSides J K p m a t b := by
  have sub := Icc_subset_Icc l.1 r.2
  exact ⟨⟨l.2,r.1,r.2.trans_lt s.rp,s.pl.trans_le (by gcongr; exact l.1),
    fun i h => s.live _ (sub h)⟩,fun i h => s.share _ (sub h),
    fun i hi j hj => s.noB i ⟨l.1.trans hi.1,hi.2⟩ j ⟨hj.1,hj.2.trans r.2⟩,
    fun i h => s.left i ⟨l.1.trans h.1,h.2⟩,
    fun i h => s.right i ⟨h.1,h.2.trans r.2⟩⟩

theorem FreeCut.of_absence (l : a < b) (r : b < c)
    (live : ∀ i ∈ Icc a c, Chord.front J K p i)
    (e : ordinate J K p b ∉ extrema (ordinate J K p))
    (n : ∀ i ∈ Icc a b, ∀ j ∈ Icc b c, ¬ StraddleB J K p .straight i j) :
    FreeCut J K p a b c :=
  ⟨l,r,live,e,fun i mi j mj d act => n i mi j mj (d.act rfl (Or.inr rfl) act)⟩
end
end Tame.Level

end
