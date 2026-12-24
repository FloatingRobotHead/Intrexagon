module

public import Peaks
public import FourMarks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Real Filter Topology
noncomputable section

def peaks (K : Knot) (H : Form) : ENat := (peakSet K H).encard

variable (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
include A kn

theorem crookedness (H : Form) (ne : H ≠ 0) : 2 ≤ peaks K H := by
  obtain ⟨a,b,c,d,s,_,ab,bc,cd,da,l,m,n,p⟩ := strict_four A K kn H ne ∅ finite_empty
  have ct := H.continuous_of_finiteDimensional.comp K.continuous
  obtain ⟨x,⟨xa,xc⟩,px⟩ := peak ct ab bc (l.trans m) (n.trans m)
  obtain ⟨y,⟨yc,ya⟩,py⟩ := peak ct cd da (n.trans p)
    (by simp only [Function.comp_apply,K.periodic a]; exact l.trans p)
  apply count_samples (K:=K) ![x,y]
  · intro i; refine ⟨_,?_,rfl⟩; fin_cases i <;> first | exact px | exact py
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  norm_num
  constructor <;> linarith

end
end Tame

end
