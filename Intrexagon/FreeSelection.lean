module

public import Intrexagon.UpperHalf

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p L t R a b : ℝ}

def Skips (J : Camera) (K : Knot) (p i : ℝ) :=
  Graph.SparsePlane J K p → proj J K p i ∉ Graph.weak J K p (Graph.ordinary J K p)

theorem Target.skip (s : Target J K p L t R) (la : L ≤ a) (br : b ≤ R)
    (non : ∃ i ∈ Ioo a b, ordinate J K p i ∉ extrema (ordinate J K p)) :
    ∃ i ∈ Ioo a b, ordinate J K p i ≠ 0 ∧ Skips J K p i := by
  obtain ⟨i,m,n⟩ := varies non 0
  by_cases thin : Graph.SparsePlane J K p
  · by_contra! bad
    let B : Set Pt := {v | v.2 = 0}
    have c : IsClosed B := isClosed_eq continuous_snd continuous_const
    let Y := proj J K p '' Ioo a b
    have inc : Ioo a b ⊆ Icc L R := Ioo_subset_Icc_self.trans (Icc_subset_Icc la br)
    have conn : IsPreconnected Y := isPreconnected_Ioo.image _ (s.cont_proj.mono inc)
    have sub : Y ⊆ B ∪ Graph.weak J K p (Graph.ordinary J K p) := by
      rintro _ ⟨x,h,rfl⟩
      by_cases z : ordinate J K p x = 0
      · exact Or.inl z
      exact Or.inr (by_contra fun q => bad x h z (fun _ => q))
    have one := Graph.Thin.isolated thin c conn sub (mem_image_of_mem _ m) n
    obtain ⟨x,h,k⟩ := varies non (ordinate J K p i)
    exact k (congrArg Prod.snd (one (mem_image_of_mem _ h) (mem_image_of_mem _ m)))
  exact ⟨i,m,n,fun h => (thin h).elim⟩

end
end Tame.Level

end
