module

public import Intrexagon.GuardWindow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B W : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

variable {w : ℝ} {Y : Set ℝ}

theorem JointData.compact_above (h : JointData J K p L l t r R b f)
    (p : (f b).1 < w) (a : GapAt f (Icc L R) (f b).2 w) :
    IsCompact (highErrors f (Ioo l r) (wings L l r R) (f b).2 w) := by
  let D := visits f (Icc l r) (f b).2
  let E := D ∩ (fun i => (f i).1) ⁻¹' Ici w
  let B := highErrors f (Ioo l r) (wings L l r R) (f b).2 w
  have c := h.frame.cont.mono h.frame.middle
  have k : IsCompact D := visits_compact isCompact_Icc c _
  have e : IsCompact E := k.of_isClosed_subset
    ((c.fst.mono (show D ⊆ Icc l r from fun _ m => m.1)).preimage_isClosed_of_isClosed
      k.isClosed isClosed_Ici) inter_subset_left
  have s : B ⊆ E := fun _ m => ⟨⟨Ioo_subset_Icc_self m.1.1,m.2.1⟩,m.2.2.le⟩
  refine e.of_isClosed_subset (isClosed_of_closure_subset ?_) s
  intro i m
  have d := closure_minimal s e.isClosed m
  have mi : i ∈ Icc L R := h.frame.middle d.1.1
  have u : (f i).2 = (f b).2 := d.1.2
  have t : w < (f i).1 := lt_of_le_of_ne d.2 (a _ mi u).symm
  have n : i ∉ ({l,r} : Set ℝ) := by
    intro b0
    have g := h.joint.only i b0 u
    exact (p.trans t).ne (congrArg (fun s => (f s).1) g.symm)
  have v : i ∈ Ioo l r :=
    ⟨d.1.1.1.lt_of_ne (fun b => n (.inl b.symm)),d.1.1.2.lt_of_ne (fun b => n (.inr b))⟩
  have out : i ∉ closure (wings L l r R) := fun g =>
    (closed_wings g).elim (fun y => v.1.not_ge y.2) (fun y => v.2.not_ge y.1)
  obtain ⟨ρ,pos,avoid⟩ := free_window h.frame.pieces v out
  have freq : ∃ᶠ j in 𝓝[Icc l r] i, j ∈ B :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp m).mono
      fun _ w => ⟨w,(s w).1.1⟩)
  obtain ⟨j,y,z⟩ := (freq.and_eventually
    ((c.fst i d.1.1).eventually (gt_mem_nhds (lt_add_of_pos_right (f i).1 pos)))).exists
  obtain ⟨⟨_,x,mx,l0,same⟩,f0,_⟩ := y
  have jx := u.trans (f0.symm.trans same)
  have low := avoid x mx (by rw [← jx,dist_self]; exact pos) (l0.trans z).le
  exact ⟨⟨v,x,mx,low.trans (sub_lt_self _ pos),jx⟩,u,t⟩

theorem GuardPlan.remove_upper (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧
      PairEjection f L l r R F (f b).2 (highErrors f (Ioo l r) (wings L l r R) (f b).2 w) M ∧
      M (f b) = f b ∧ JointData J K p L l t r R b (M ∘ f) ∧
      OutsideGap (M ∘ f) L R b Y W z w ∧
      ∀ i ∈ highErrors (M ∘ f) (Ioo l r) (wings L l r R) ((M ∘ f) b).2 z,
        ((M ∘ f) i).1 < w := by
  obtain ⟨M,s,e,a⟩ := h.lift_compact g.hi g.free_hi cf fr (h.compact_above g.hi g.free_hi)
    (fun _ m _ => q.above h g m) pos
  have v := a.at_point h.joint.mem
  have o := h.ejected_at e v
  have d := g.after q.toRemoteSets e v
  refine ⟨M,s,e,v,o,d,?_⟩
  rintro i ⟨⟨mi,j,mj,lt,r⟩,u,_⟩
  have hi := h.frame.pieces.first mi
  have k := d.free_hi i hi u
  refine lt_of_not_ge fun y => ?_
  have bad := lt_of_le_of_ne y k.symm
  have u0 := u.trans (congrArg Prod.snd v)
  simp only [Function.comp_apply,e.height] at lt bad
  obtain ⟨x,y⟩ := e.keeps _ (h.frame.pieces.last mj) i hi ⟨mj,mi,lt⟩ r.symm
  have he : (f i).2 = (f j).2 := by
    simpa only [Function.comp_apply,y.at_point hi,x.at_point (h.frame.pieces.last mj)] using r
  exact (e.removes i hi u0).1 ⟨⟨mi,j,mj,lt,he⟩,(congrArg Prod.snd (y.at_point hi)).symm.trans u0,bad⟩

theorem GuardPlan.push_remaining (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (low : ∀ i ∈ highErrors f (Ioo l r) (wings L l r R) (f b).2 z, (f i).1 < w)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ HighPush f L b R (Ioo l r) (wings L l r R) z F
      (nearbyHull (proj J K p) (Ioo l r) b) M := by
  have k := h.frame
  let B := highErrors f (Ioo l r) (wings L l r R) (f b).2 z
  have s : B ⊆ visits f (Icc L R) (f b).2 := fun i m => ⟨k.pieces.first m.1.1,m.2.1⟩
  obtain ⟨M,v,u⟩ := push_targets k.cont isCompact_Icc k.inj (k.thin _)
    cf fr.free h.weak.small s (fun i m => q.below h g m (low i m)) pos
  exact ⟨M,v,u,g.free_lo,g.lo⟩

theorem GuardPlan.remove_high (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M N, Stack.Small (M.trans N) δ ∧ PL.Made M ∧ (∀ v, (M v).1 = v.1) ∧ EqOn M id F ∧
      M (f b) = f b ∧ JointData J K p L l t r R b (M ∘ f) ∧ OutsideGap (M ∘ f) L R b Y W z w ∧
      HighPush (M ∘ f) L b R (Ioo l r) (wings L l r R) z F
        (nearbyHull (proj J K p) (Ioo l r) b) N := by
  obtain ⟨M,s,e,a,o,d,v⟩ := q.remove_upper h g cf fr (half_pos pos)
  have fr' : ColumnFree F ((M ∘ f) b).2 := by rwa [show (M ∘ f) b = f b from a]
  obtain ⟨N,r,u⟩ := q.push_remaining o d v cf fr' (half_pos pos)
  exact ⟨M,N,small_pair s r,e.approx,e.height,e.fixed,a,o,d,u⟩

end
end Tame.Level

end
