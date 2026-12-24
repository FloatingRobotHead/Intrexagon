module

public import RearKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Rear
open Set Metric
noncomputable section

variable (K : Knot) {τ w : ℝ}

theorem physicalKey_compact (τ : ℝ) :
    ∃ B : Set Data, IsCompact B ∧
      ∀ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ),
        key K hw hs x ∈ B := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨range (freeKey K (τ := τ)), isCompact_range (freeKey_cont K),?_⟩
  intro w hw hs x
  exact ⟨(physicalFrame hw hs x,wz K hw hs x),rfl⟩

theorem physicalKey_eq {w' : ℝ}
    (hw : 0 < w) (hs : w < 1/2) (hw' : 0 < w') (hs' : w' < 1/2)
    {x y : FrameBase τ} (base : x.1 = y.1) (g : ∀ i, gap w x i = gap w' y i) :
    key K hw hs x = key K hw' hs' y := by
  have f : physicalFrame hw hs x = physicalFrame hw' hs' y :=
    Prod.ext base (funext fun i => Subtype.ext (g i))
  have s : start x true = start y true := by simp only [start,base]
  have e : chord K w x = chord K w' y := by rw [chord,chord,s,g]
  have l : wz K hw hs x = wz K hw' hs' y := by
    refine Prod.ext (congrArg wrap s) (Subtype.ext ?_)
    change ‖chord K w x‖⁻¹ • chord K w x = ‖chord K w' y‖⁻¹ • chord K w' y
    rw [e]
  rw [key,key,f,l]

end
end Tame.Ray.Box.Rear

end
