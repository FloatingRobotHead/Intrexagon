module

public import Input

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Filter Topology
noncomputable section

def peakSet (K : Knot) (H : Form) : Set Space :=
  K.curve '' {x | IsLocalMax (H ∘ K.curve) x}

lemma peak {f : ℝ → ℝ} (cf : Continuous f) {a b c : ℝ}
    (ab : a < b) (bc : b < c) (l : f a < f b) (r : f c < f b) :
    ∃ x ∈ Ioo a c, IsLocalMax f x := by
  obtain ⟨x,⟨hx,hy⟩,m⟩ := isCompact_Icc.exists_isMaxOn
    ⟨b,⟨ab.le,bc.le⟩⟩ cf.continuousOn
  have e : f b ≤ f x := m (show b ∈ Icc a c from ⟨ab.le,bc.le⟩)
  have u := hx.lt_of_ne (fun h => (l.trans_le e).ne (congrArg f h))
  have v := hy.lt_of_ne (fun h => (r.trans_le e).ne (congrArg f h.symm))
  exact ⟨x,⟨u,v⟩,m.isLocalMax (Icc_mem_nhds u v)⟩

end
end Tame

end
