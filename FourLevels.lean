module

public import FourMarks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Real Filter Topology
noncomputable section

variable (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
include A kn

theorem four_avoiding (H : Form) (ne : H ≠ 0) (B : Set ℝ) (fin : B.Finite) :
    ∃ s : ℝ, s ∉ B ∧ 4 ≤ (range K.curve ∩ {p | H p = s}).encard := by
  obtain ⟨a,b,c,d,s,out,ab,bc,cd,da,l,m,n,p⟩ := strict_four A K kn H ne B fin
  have ct := H.continuous_of_finiteDimensional.comp K.continuous
  obtain ⟨x,⟨xa,xb⟩,ex⟩ := intermediate_value_Ioo ab.le ct.continuousOn (show s ∈ _ from ⟨l,m⟩)
  obtain ⟨y,⟨yb,yc⟩,ey⟩ := intermediate_value_Ioo' bc.le ct.continuousOn (show s ∈ _ from ⟨n,m⟩)
  obtain ⟨z,⟨zc,zd⟩,ez⟩ := intermediate_value_Ioo cd.le ct.continuousOn (show s ∈ _ from ⟨n,p⟩)
  have last : (H ∘ K.curve) (a+1) < s := by simpa only [Function.comp_apply,K.periodic a] using l
  obtain ⟨u,⟨ud,ua⟩,eu⟩ := intermediate_value_Ioo' da.le ct.continuousOn (show s ∈ _ from ⟨last,p⟩)
  refine ⟨s,out,count_samples (K:=K) ![x,y,z,u] ?_ ?_⟩
  · intro i; refine ⟨mem_range_self _,?_⟩
    fin_cases i <;> first | exact ex | exact ey | exact ez | exact eu
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num <;> constructor <;> linarith

theorem four_sections (H : Form) (ne : H ≠ 0) :
    ∃ s : ℝ, 4 ≤ (range K.curve ∩ {p | H p = s}).encard := by
  obtain ⟨s,_,h⟩ := four_avoiding A K kn H ne ∅ finite_empty
  exact ⟨s,h⟩

end
end Tame

end
