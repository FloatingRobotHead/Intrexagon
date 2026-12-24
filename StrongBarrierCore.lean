module

public import StrongPatchDef
public import ConeTags

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {D : ConeTest K} {t : Time} {Z : Set FourPoints}

theorem Removed.cutoff (bar : D.Removed Z)
    (Q : StageFrame → ℝ) (G : FrameField)
    (lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t,v) : StageFrame), Q y = y.1.val - t.val ∧
        ∀ i r, G i (y,r) = 0) :
    ∃ g : C(StageFrame,ℝ), (∀ p, g p ∈ Icc (0:ℝ) 1) ∧ (∀ v ∈ Z, g (t,v) = 1) ∧
      ∀ u x, g (u,x) ≠ 0 → Q (u,x) = 0 →
        u = t ∧ ∀ i r, G i ((u,x),r) = 0 := by
  let S := {y : StageFrame | Q y = y.1.val - t.val ∧
        ∀ i r, G i (y,r) = 0}
  have incl : ({t} ×ˢ Z : Set StageFrame) ⊆ interior S := by
    rintro ⟨u,v⟩ ⟨(rfl : u = t),hv⟩
    exact mem_interior_iff_mem_nhds.mpr (lock v hv)
  obtain ⟨g,off,on,bd⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := S)).isClosed_compl (isClosed_singleton.prod bar.compact.isClosed)
    (disjoint_left.mpr fun _ h k => h (incl k))
  refine ⟨g,bd,fun v hv => on ⟨rfl,hv⟩,?_⟩
  intro u x ne eq
  have h : (u,x) ∈ S :=
    interior_subset (by_contra fun bad => ne (off bad))
  exact ⟨Subtype.ext (sub_eq_zero.mp (h.1.symm.trans eq)),h.2⟩

end
end Tame.Ray.Box.ConeTest

end
