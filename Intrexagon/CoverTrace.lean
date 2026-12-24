module

public import Intrexagon.CoverZone

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z}

theorem MiddlePush.outer (w : MiddlePush f L l r R u z F M)
    (hi : i ∈ Icc L R) (n : i ∉ Ioo l r) : M (f i) = f i := by
  by_contra e
  exact n (w.change i hi e).piece

theorem MiddlePush.wing (w : MiddlePush f L l r R u z F M)
    (m : j ∈ wings L l r R) : Still f (Icc L R) M j := by
  have e : j ∈ (Icc l r)ᶜ := fun t =>
    m.elim (fun v => v.2.not_ge t.1) (fun v => v.1.not_ge t.2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isClosed_Icc.isOpen_compl.mem_nhds e)] with x hx y
  exact w.outer hx (fun a => y (Ioo_subset_Icc_self a))

theorem MiddlePush.stays (w : MiddlePush f L l r R u z F M)
    (h : PairFrame f L l r R) (mi : i ∈ Ioo l r) (mj : j ∈ wings L l r R)
    (lt : (M (f j)).1 < (M (f i)).1) (e : (M (f i)).2 = (M (f j)).2) :
    (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧ (f i).2 ≠ u ∧ Still f (Icc L R) M i := by
  rw [w.height,w.height] at lt
  rw [(w.wing mj).at_point (h.pieces.last mj)] at e
  have k := h.pieces.first mi
  have ei : M (f i) = f i := by
    by_contra n
    exact (w.change i k n).clear _ mj lt e
  rw [ei] at e
  have b : i ∈ conflicts f (Ioo l r) (wings L l r R) := ⟨mi,j,mj,lt,e⟩
  have away : (f i).2 ≠ u := fun y => w.moves i ⟨b,y⟩ (by rw [ei,y])
  exact ⟨lt,e,away,w.quiet i k ⟨i,b,rfl⟩ away ei j mj lt e⟩

theorem MiddlePush.next (w : MiddlePush f L l r R u z F M)
    (h : MiddleData J K p L l t r R f) : MiddleData J K p L l t r R (M ∘ f) := by
  refine ⟨h.target,h.survey,h.dust,h.frame.moved (w.thin ordConnected_Icc h.frame.thin),?_⟩
  intro i mi j mj lt e
  obtain ⟨a,b,_,c⟩ := w.stays h.frame mi mj lt e
  have v := h.traces i mi j mj a b
  exact ⟨v.aligned,v.off,v.weak,v.high.still c,v.low.still (w.wing mj)⟩

theorem MiddlePush.shrinks (w : MiddlePush f L l r R u z F M)
    (h : PairFrame f L l r R) :
    ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R) ⊆
      ErrorFootprint f (Ioo l r) (wings L l r R) \ {u} := by
  rintro _ ⟨i,⟨mi,j,mj,lt,e⟩,rfl⟩
  obtain ⟨a,b,n,c⟩ := w.stays h mi mj lt e
  simp only [Function.comp_apply,c.at_point (h.pieces.first mi)]
  exact ⟨⟨i,⟨mi,j,mj,a,b⟩,rfl⟩,n⟩

end
end Tame.Level

end
