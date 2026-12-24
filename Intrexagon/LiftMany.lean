module

public import Intrexagon.UpperReserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I B W V : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem GapAt.after (q : GapAt f I u z) {S : ℝ → ℝ → Prop}
    (e : Eject f I S F u B M) : GapAt (M ∘ f) I u z := by
  intro i m y
  rw [Function.comp_apply,e.height]
  exact q i m (e.visits (show i ∈ visits (M ∘ f) I u from ⟨m,y⟩)).2

theorem OutsideGap.after {Y : Set ℝ} (q : OutsideGap f L R b Y W x y)
    (a : RemoteSets J K p L R b Y W)
    (e : PairEjection f L l r R F (f b).2 B M) (v : M (f b) = f b) :
    OutsideGap (M ∘ f) L R b Y W x y := by
  have z := congrArg Prod.snd v
  refine ⟨(congrArg Prod.fst v).symm ▸ q.lo,(congrArg Prod.fst v).symm ▸ q.hi,?_,?_,?_,?_⟩
  · rw [show (M ∘ f) b = f b from v]
    exact q.free_lo.after e
  · rw [show (M ∘ f) b = f b from v]
    exact q.free_hi.after e
  · intro i m k
    rw [Function.comp_apply,e.height]
    exact q.first i m (e.visits (show i ∈ visits (M ∘ f) (Icc L R) (f b).2 from
      ⟨a.sy m,k.trans z⟩)).2
  intro j m k
  rw [Function.comp_apply,e.height]
  exact q.last j m (e.visits (show j ∈ visits (M ∘ f) (Icc L R) (f b).2 from
    ⟨a.sw m,k.trans z⟩)).2

theorem JointData.lift_compact (h : JointData J K p L l t r R b f)
    (hi : (f b).1 < z) (gap : GapAt f (Icc L R) (f b).2 z)
     (cf : IsClosed F) (fr : ColumnFree F (f b).2)
    (k : IsCompact B) (loc : ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 →
      ∃ V ∈ 𝓝 i, CanLiftOff f (Icc L R) (wings L l r R) V (f b).2 z) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ PairEjection f L l r R F (f b).2 B M ∧ Still f (Icc L R) M b := by
  refine ReservedCover.start ?_ h.frame.pieces h.frame.thin cf fr.free k pos
  intro i m y
  obtain ⟨V,n,g⟩ := loc i m y
  exact ⟨V,n,h.lift_off g hi gap⟩

end
end Tame.Level

end
