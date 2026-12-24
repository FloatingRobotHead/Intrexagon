module

public import Intrexagon.ShortUpper
public import Intrexagon.Restore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {W V : Set ℝ} {F : Set Strip} {ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

theorem JointData.exhaust_upper (h : JointData J K p L l t r R r f)
    (q : ShortOrdinary J K p L a l t r R)
    (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f r).2) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) r F
        (highErrors f (Ioo l r) (wings L l r R) (f r).2 (f r).1) M ∧
      Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f r).2 M ∧
      ∀ i ∈ conflicts (M ∘ f) (Ioo l r) (wings L l r R),
        (M (f i)).2 = (f r).2 → (M (f i)).1 < (f r).1 := by
  obtain ⟨M,e,b⟩ := h.exhaust cf fr (h.short_available q)
  refine ⟨M,e,b,?_⟩
  rintro i ⟨mi,j,mj,lt,s⟩ u
  have vi := h.frame.pieces.first mi
  have vj := h.frame.pieces.last mj
  simp only [Function.comp_apply,e.height] at lt s ⊢
  obtain ⟨i0,out⟩ := e.fiber i vi u
  have j0 := (e.fiber j vj (s.symm.trans u)).1
  have ne : (f i).1 ≠ (f r).1 := fun l0 => mi.2.ne (h.frame.inj vi h.joint.mem (Prod.ext l0 i0))
  exact ne.lt_or_gt.resolve_right fun y => out ⟨⟨mi,j,mj,lt,i0.trans j0.symm⟩,i0,y⟩

end
end Tame.Level

end
