module

public import Intrexagon.MixedReserve
public import Intrexagon.JointExhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i k x y z L l r R : ℝ} {f : ℝ → Strip} {D B : Set ℝ}
  {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {v : Z}

theorem MiddleData.mix_available (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (k : CanMix f (Icc L R) (Ioo l r) (wings L l r R) B b (f b).2) :
    Available f L l r R b B := by
  obtain ⟨cl,z,U,T,high,q⟩ := k
  have m : b ∈ visits f (Icc L R) (f b).2 := ⟨s.mem,rfl⟩
  have out : b ∉ B := fun n => high.not_gt ((q.edge _ m n).self_of_nhdsWithin m.1).2.1
  obtain ⟨W,_,bv,o,k,_⟩ := Thin.windows (h.frame.thin _) h.frame.cont h.frame.inj
    isCompact_Icc m cl out ((h.frame.cont.fst b m.1).eventually (lt_mem_nhds high))
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  have dis := middle_disjoint L l r R
  intro M F D e a
  exact reserve_one (B := B) (s.uniform h.frame h.weak W bv o) h.frame.whole h.frame.cont
    h.frame.inj sm q.side q.sparse cl s.mem bv
    {x ∈ W | x ∈ Ioo l r ∧ (f x).1 < z} (sep_subset _ _) (by
      intro x mx bx
      have wx : x ∈ W := Classical.byContradiction fun n => (k x mx n).1 bx
      filter_upwards [o x mx,q.edge x mx bx] with y wy h
        using ⟨⟨wy.mpr wx,h.1,h.2.1⟩,h.2.2⟩) (by
      intro x mx
      right
      by_cases xw : x ∉ W
      · left
        filter_upwards [(k x mx xw).2] with y ky _ h t
        rcases t with t|t
        · exact (disjoint_left.mp dis h.2.1 t.1).elim
        exact ((t.2.2.trans h.2.2).not_gt ky.2).elim
      rcases q.core x mx with guard|pin
      · left
        filter_upwards [guard] with _ g _ h t
        rcases t with t|t
        · exact (disjoint_left.mp dis h.2.1 t.1).elim
        exact g (t.2.2.trans h.2.2) t.1
      exact .inr (((o x mx).mono fun _ h => h.mpr (not_not.mp xw)).and pin)) e a

end
end Tame.Level

end
