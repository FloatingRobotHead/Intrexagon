module

public import GridChoice
public import GridPath
public import SquarePin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def GridCases (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  (¬ CollinearFrame K hw hs x → vertices K w x ∈ Covered K) ∧
    (CollinearFrame K hw hs x → CompletedForward K hw hs x)

theorem grid_cases {x : FrameBase τ} {a b κ : Time} {r s σ c p μ : ℝ} {E : Errors τ}
    (no : ¬ Minor.HasCertificate K) (h : Realized K hw hs σ c p μ κ E x a b r s)
    (ahead : AheadHits K x a b) : GridCases K hw hs x := by
  have f := h.fit
  refine ⟨?_,fun cf => ⟨a,b,f.order,f.width,f.separated,all_on_frame_line f cf,ahead⟩⟩
  intro off
  obtain ⟨P,hp,on⟩ := fitted_plane f no off
  apply covered_iff.mpr
  refine ⟨P,hp,?_⟩
  intro j
  rw [← six_frame K hw hs x a b j]
  exact on _

end
end Tame.Ray.Box

end
