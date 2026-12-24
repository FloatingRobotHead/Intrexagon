module

public import Intrexagon.OpenSign
public import Intrexagon.PartialOrderMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D Q P : Set ℝ}

theorem Deficient.extreme (n : Deficient J K p m i j) (f : Bond J K p i j)
    (sg : Signed m (ordinate J K p j)) :
    ordinate J K p j ∈ extrema (ordinate J K p) := by
  by_contra u
  exact n.sign f sg (full_of_both (nonextreme f.high rfl u))

theorem one_value (c : IsPreconnected T) (live : ∀ i ∈ T, front J K p i)
    (ext : ∀ i ∈ T, ordinate J K p i ∈ extrema (ordinate J K p))
    (e : i ∈ T) : ∀ j ∈ T, ordinate J K p j = ordinate J K p i := by
  have a : ContinuousOn (ordinate J K p) T :=
    fun _ x => (view_ct (live _ x)).snd.continuousWithinAt
  have sub : ordinate J K p '' T ⊆ extrema (ordinate J K p) := by
    rintro _ ⟨j,m,rfl⟩
    exact ext j m
  exact fun _ h => (extrema_countable _).isTotallyDisconnected _ sub (c.image _ a)
    (mem_image_of_mem _ h) (mem_image_of_mem _ e)

theorem TerminalB.conflicts (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Ico L b)
    (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (f : i ∈ Flow.conflicts (Chord.image J K p) P Q)
    (sg : Signed m (ordinate J K p i)) : ordinate J K p i ∈ extrema (ordinate J K p) := by
  obtain ⟨mi,j,mj,h,e⟩ := f
  obtain ⟨x,lj,jb⟩ := a _ mj
  obtain ⟨y,bi,ir⟩ := c _ mi
  exact (B.deficient r v x y lj jb bi ir dr).extreme
    ⟨r.live _ ⟨lj,jb.le.trans (B.lt.le.trans dr)⟩,r.live _ ⟨lb.trans bi.le,ir⟩,e.symm,h⟩ sg

end
end Tame.Level

end
