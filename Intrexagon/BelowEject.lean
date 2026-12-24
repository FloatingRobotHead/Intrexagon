module

public import Intrexagon.CanEject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf Chord Tame.Placed Support Level
noncomputable section
variable {L b R p i : ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot}

theorem can_weak_below (l : L < R) (c : ContinuousOn f (Icc L R))
    (h : b ∈ Icc L R) (k : i ∈ Icc L R) (ne : i ≠ b)
    (eq : (f i).2 = (f b).2) (q : Graph.SparsePlane J K p)
    (a : OrdinaryContact J K p f (Icc L R) b i) :
    ∃ B ∈ 𝓝 i, CanEject f (Icc L R) B b (f b).2 := by
  obtain ⟨H,m,z,e⟩ := a.patch
  rw [nhdsWithin_prod_eq] at e
  obtain ⟨S,s,T,t,v⟩ := mem_prod_iff.mp e
  obtain ⟨x,y,_,d,w,g⟩ := Tip.window l h (eventually_mem_set.mpr t)
  obtain ⟨x',y',_,d',w',g'⟩ := Tip.window l k (eventually_mem_set.mpr s)
  refine can_of_windows (H := H.trans (Homeomorph.neg Z)) c isCompact_Icc d w h
    isCompact_Icc d' w' k ne eq q z ?_
  intro j mj r mr
  obtain ⟨u,n⟩ := v (show (r,j) ∈ S ×ˢ T from ⟨g' r mr,g j mj⟩)
  refine ⟨?_,fun z => z ▸ n z.symm⟩
  change -(H (f j).2).2 - -(H (f r).2).2 ≤ m * |-(H (f j).2).1 - -(H (f r).2).1|
  rwa [neg_sub_neg,neg_sub_neg]

end
end Tame.Clear

end
