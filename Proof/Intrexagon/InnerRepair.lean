module

public import Intrexagon.OuterRepair
public import Intrexagon.InnerTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j x z L l r R : ℝ} {f : ℝ → Strip} {D B V : Set ℝ}
  {δ ε : ℝ} {M : Strip ≃ₜ Strip} {v : Z}

variable {w γ : ℝ} {A C : Strip ≃ₜ Strip}

theorem finish_inner_shift (h : MiddleData J K p L l t r R f)
    (q : Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (ceiling (f r).2 δ a) (f r).2 A)
    (fix : A (f r) = f r)
    (pos : 0 < δ) (s : InnerClean (A ∘ f) L l r R b)
    (err : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)) :
    ∃ B, Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ B := by
  let g := A ∘ f
  obtain ⟨z,w,m,wl,_,k⟩ := s.frame.room s.high (lt_add_one _)
  have hit : (g r).2 ∈ lowTraceAt g (wings L l r R) z := by
    obtain ⟨i,⟨mi,j,mj,l0,e⟩,p⟩ := err
    exact ⟨j,⟨mj,(l0.trans ((s.low i mi p).trans wl)).le⟩,e.symm.trans p⟩
  obtain ⟨X,tip,_,plan⟩ := s.tip m.1 hit
  obtain ⟨γ,M,hor,frame,off,move,clear,after,fixed,free,_⟩ :=
    s.frame.shift_tip (V := Iio z) pos m k s.clear isCompact_Icc s.frame.middle
      isOpen_Iio (disjoint_left.mpr fun _ h a => a.1.not_gt h)
      (fun i v n e => (s.low _ (middle_away v (fun t => n (s.joint.only i t e))) e).trans wl)
      tip hit plan (by
        dsimp only
        intro i mi j mj lt
        refine Or.inl ⟨Ioo_subset_Icc_self mi,fun u => lt_trans lt u,fun a v => ?_⟩
        exact ⟨j,⟨mj,le_of_not_gt (fun p => v ⟨p,lt.trans a.2⟩)⟩,rfl⟩)
  obtain ⟨ε,pe,ex,empty,outer⟩ := shift_collar frame.cont free move.2
    isCompact_Icc frame.middle isOpen_Iio after
  have zw := lt_add_of_pos_right z pe
  refine finish_shift (U:=Ioi (z+ε)) (V:=Iio z) h q (fun _ m => .inl m) fix
    hor frame off move clear pe ex isOpen_Iio ?_ ?_ ?_
  · exact fun i m u => (empty i m u).symm.imp_right (·.trans (sub_lt_self _ pe))
  · intro i j v _ m
    have b : _ < z := outer j (Ioo_subset_Icc_self v.2.1) m
    exact ⟨v.2.2.trans b,b⟩
  intro D d wd
  obtain ⟨C,j,lo,hi⟩ := d.lower wd zw
  exact ⟨C,j,fun x b => lo x (le_of_lt b),fun x b => by rw [fixed x b,hi x (le_of_lt b)]⟩

end
end Tame.Level

end
