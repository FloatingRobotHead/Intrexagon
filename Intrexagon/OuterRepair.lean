module

public import Intrexagon.ShiftCollar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

variable {w γ : ℝ} {A C : Strip ≃ₜ Strip}

theorem outside_shift (s : EqOn M id (wall u ε)) {x : Strip}
    (v : ε < dist (M x).2 u) : M x = x :=
  M.injective (s (show M x ∈ wall u ε from not_lt.mpr v.le))

theorem finish_shift {U : Set ℝ} (h : MiddleData J K p L l t r R f)
    (q : Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f r).2 A)
    (sub : wall (f r).2 δ ⊆ F) (fix : A (f r) = f r)
    (hm : Horizontal (wall ((A ∘ f) r).2 δ) M) (frame : PairFrame (M ∘ A ∘ f) L l r R)
    (wm : EqOn M id (wall ((A ∘ f) r).2 γ))
    (move : (M ((A ∘ f) r)).2 ∈ ball ((A ∘ f) r).2 γ ∧ (M ((A ∘ f) r)).2 ≠ ((A ∘ f) r).2)
    (clean : ∀ v ∈ closedBall ((A ∘ f) r).2 γ,
      v ∈ ErrorFootprint (M ∘ A ∘ f) (Ioo l r) (wings L l r R) → v = ((A ∘ f) r).2)
    (pe : 0 < ε)
    (ex : ε < dist (M ((A ∘ f) r)).2 ((A ∘ f) r).2) (oV : IsOpen V)
    (empty : ∀ i ∈ Icc L R, (M (A (f i))).2 ∈ closedBall ((A ∘ f) r).2 ε →
      (M (A (f i))).1 ∈ U ∨ (M (A (f i))).1 ∈ V)
    (near : ∀ i j, adverse (M ∘ A ∘ f) (Ioo l r) (wings L l r R) i j →
      (M (A (f i))).2 ∈ closedBall ((A ∘ f) r).2 ε → (M (A (f j))).2 ∈ closedBall ((A ∘ f) r).2 ε →
      (M (A (f i))).1 ∈ V ∧ (M (A (f j))).1 ∈ V)
    (patch : ∀ {D}, Horizontal F D → EqOn D id (wall (f r).2 ε) →
      ∃ C, Horizontal (wall (f r).2 ε) C ∧ (∀ x, x.1 ∈ U → C x = x) ∧
        ∀ x, x.1 ∈ V → C (M x) = D x) :
    ∃ B, Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ B := by
  let u := (f r).2
  have eq : (A ∘ f) r = f r := fix
  rw [eq] at hm wm move clean ex empty near
  have eg := ex.trans (mem_ball.mp move.1)
  have ed : ε < δ := by
    apply ex.trans
    by_contra! bad
    have e : M (f r) = f r := M.injective (hm.fixed (show M (f r) ∈ wall u δ from not_lt.mpr bad))
    exact move.2 (congrArg Prod.snd e)
  obtain ⟨N,n,agr,tn,k⟩ := q.restore _ pe
  have d := q.toHorizontal.symm.trans n
  have wd : EqOn (A.symm.trans N) id (wall u ε) := by
    intro x m
    have l : A (A.symm x) ∈ wall u ε := by rwa [A.apply_symm_apply]
    exact (agr l).symm.trans (A.apply_symm_apply x)
  obtain ⟨C,j,lo,hi⟩ := patch d wd
  let B := A.trans M
  let H := B.trans C
  have ha : Horizontal (wall u δ) A := ⟨q.approx,q.height,q.fixed.mono sub⟩
  have hb := ha.trans hm
  have hc : Horizontal (wall u δ) C :=
    ⟨j.approx,j.height,fun _ m => j.fixed (fun p => m (ball_subset_ball ed.le p))⟩
  have hh : Horizontal (wall u δ) H := hb.trans hc
  have c := h.frame.cont
  have b := B.continuous.comp_continuousOn c
  have h0 := H.continuous.comp_continuousOn c
  have close (i) (m : i ∈ Icc L R) (p : (B (f i)).1 ∈ V) :
      H ∘ f =ᶠ[𝓝[Icc L R] i] N ∘ f := by
    filter_upwards [(b.fst i m).eventually (oV.mem_nhds p)] with y a
    change (M (A (f y))).1 ∈ V at a
    rw [hm.height] at a
    change C (M (A (f y))) = N (f y)
    rw [hi _ a,Homeomorph.trans_apply,A.symm_apply_apply]
  have out (x : Strip) (l : ε < dist (H x).2 u) : H x = B x := outside_shift j.fixed l
  have far (x : Strip) (l : γ < dist (H x).2 u) : H x = N x := by
    have e := out x (eg.trans l)
    have z : H x = A x := e.trans (outside_shift (x := A x) wm (by rwa [← show H x = M (A x) from e]))
    exact z.trans (agr (show A x ∈ wall u ε by rw [← z]; exact not_lt.mpr (eg.trans l).le))
  have away (i) (m : i ∈ Icc L R) (p : γ < dist (H (f i)).2 u) :
      H ∘ f =ᶠ[𝓝[Icc L R] i] N ∘ f := by
    filter_upwards [((h0.snd i m).tendsto.dist tendsto_const_nhds).eventually (lt_mem_nhds p)]
      with a d using far _ d
  have inside (x : Strip) (p : dist (H x).2 u ≤ ε) : (B x).2 ∈ closedBall u ε := by
    by_cases t : (B x).2 ∈ ball u ε
    · exact ball_subset_closedBall t
    have e : H x = B x := j.fixed t
    exact mem_closedBall.mpr (by rwa [← e])
  have th (v) : Thin (H ∘ f) (Icc L R) v := by
    apply (frame.thin v).preserve ordConnected_Icc
    intro i m right e ne
    have moved : H (f i) ≠ B (f i) := fun y => ne ((congrArg Prod.snd y).symm.trans e)
    have l := (empty i m (ball_subset_closedBall
      (show (B (f i)).2 ∈ ball u ε from by_contra fun z => moved (j.fixed z)))).resolve_left
      (fun y => moved (lo _ y))
    exact ((tn v).frequently_ne right |>.and_eventually
      ((close i m l).filter_mono (nhdsWithin_le_of_mem right))).mono fun _ z b =>
        z.1 ((congrArg Prod.snd z.2).symm.trans b)
  refine ⟨H,rigid_clear h hh th ?_ ?_⟩
  · intro i mi j mj t v
    have ord : adverse (M ∘ A ∘ f) (Ioo l r) (wings L l r R) i j := by
      refine ⟨t.1,t.2.1,?_⟩
      change (B (f i)).1 < (B (f j)).1
      rw [hb.height,hb.height]
      exact t.2.2
    have both : (H ∘ f =ᶠ[𝓝[Icc L R] i] N ∘ f) ∧ (H ∘ f =ᶠ[𝓝[Icc L R] j] N ∘ f) := by
      by_cases l : dist (H (f i)).2 u ≤ ε
      · obtain ⟨x,y⟩ := near i j ord (inside _ l) (inside _ (by rwa [← v]))
        exact ⟨close _ mi x,close _ mj y⟩
      have p := lt_of_not_ge l
      have ei := out (f i) p
      have ej := out (f j) (by rwa [← v])
      have far : γ < dist (H (f i)).2 u := by
        by_contra! z
        have b : (B (f i)).2 = (B (f j)).2 := by rwa [← ei,← ej]
        have k : (B (f i)).2 = u := clean _ (mem_closedBall.mpr (by rwa [← ei]))
          ⟨j,⟨ord.2.1,i,ord.1,ord.2.2,b.symm⟩,b.symm⟩
        exact (pe.trans p).ne' (by rw [ei,k,dist_self])
      exact ⟨away _ mi far,away _ mj (by rwa [← v])⟩
    obtain ⟨x,y⟩ := both
    have vi : H (f i) = N (f i) := x.self_of_nhdsWithin mi
    have vj : H (f j) = N (f j) := y.self_of_nhdsWithin mj
    obtain ⟨p,d⟩ := k _ mi _ mj t (by rwa [← vi,← vj])
    exact ⟨(x.and p).mono fun _ a => a.1.trans a.2,(y.and d).mono fun _ a => a.1.trans a.2⟩
  have center : H (f r) = M (f r) := by
    have m : B (f r) = M (f r) := congrArg M fix
    exact (show C (B (f r)) = B (f r) from
      j.fixed (show B (f r) ∈ wall u ε by rw [m]; exact not_lt.mpr ex.le)).trans m
  rintro ⟨i,⟨mi,j,mj,l,e⟩,v⟩
  have g : (H (f i)).2 = (M (f r)).2 := v.trans (congrArg Prod.snd center)
  have y : (H (f j)).2 = (M (f r)).2 := e.symm.trans g
  have ei := out (f i) (by rw [g]; exact ex)
  have ej := out (f j) (by rw [y]; exact ex)
  apply move.2
  apply clean _ (ball_subset_closedBall move.1)
  simp only [Function.comp_apply,ei,ej] at l e
  exact ⟨i,⟨mi,j,mj,l,e⟩,(congrArg Prod.snd ei).symm.trans g⟩

theorem Restorable.repair (q : Restorable f (Icc L R)
    (adverse f (Ioo l r) (wings L l r R)) F (f r).2 A)
    (h : MiddleData J K p L l t r R f) (sub : wall (f r).2 δ ⊆ F) (fix : A (f r) = f r)
    (hit : ((A ∘ f) r).2 ∉ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)) :
    Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ A := by
  refine rigid_clear h ⟨q.approx,q.height,fun _ m => q.fixed (sub m)⟩
    q.thin ?_ hit
  intro j mj i mi a g
  refine q.rigid mj mi a g ?_ h.frame.cont
  intro y
  apply hit
  have l0 : ((A ∘ f) j).1 < ((A ∘ f) i).1 := by
    simp only [Function.comp_apply,q.height]
    exact a.2.2
  exact ⟨i,⟨a.2.1,j,a.1,l0,g.symm⟩,g.symm.trans (y.trans (congrArg Prod.snd fix).symm)⟩

theorem finish_outer_shift (h : MiddleData J K p L l t r R f)
    (q : Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (fence (f r).2 δ a) (f r).2 A)
    (fix : A (f r) = f r)
    (pos : 0 < δ) (s : OuterClean (A ∘ f) L l r R b)
    (err : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)) :
    ∃ B, Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ B := by
  let g := A ∘ f
  obtain ⟨z,w,m,_,wl,k⟩ := s.frame.room (sub_one_lt _) s.high
  have hit : (g r).2 ∈ aboveTrace g (Ioo l r) w := by
    obtain ⟨i,⟨mi,j,mj,l0,e⟩,p⟩ := err
    exact ⟨i,⟨mi,((wl.trans (s.low j mj (e.symm.trans p))).trans l0).le⟩,p⟩
  obtain ⟨X,tip,_,plan⟩ := s.tip m.2 hit
  have start : Icc r R ∈ 𝓝[outerClosed L l r R] r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.frame.gap)]
      with i v y using v.resolve_left fun a => y.not_ge a.2
  obtain ⟨γ,M,hor,frame,off,move,clear,after,fixed,_,free⟩ :=
    s.frame.shift_tip (V := Ioi w) pos m k s.clear (isCompact_Icc.union isCompact_Icc)
      s.frame.exterior isOpen_Ioi (disjoint_left.mpr fun _ h a => a.2.not_gt h)
      (fun i v n e => wl.trans (s.low _ (wing_away v (fun t => n (s.joint.only i t e))) e))
      (tip.filter_mono (nhdsWithin_le_of_mem start)) hit plan (by
        dsimp only
        intro i mi j mj lt
        refine Or.inr ⟨wings_closed_in mj,fun u => lt_trans u lt,fun a v => ?_⟩
        exact ⟨i,⟨mi,le_of_not_gt (fun p => v ⟨a.1.trans lt,p⟩)⟩,rfl⟩)
  obtain ⟨ε,pe,ex,empty,outer⟩ := shift_collar frame.cont free move.2
    (isCompact_Icc.union isCompact_Icc) frame.exterior isOpen_Ioi after
  have zw := sub_lt_self w pe
  refine finish_shift (U:=Iio (w-ε)) (V:=Ioi w) h q (fun _ m => .inl m) fix
    hor frame off move clear pe ex isOpen_Ioi ?_ ?_ ?_
  · exact fun i m u => (empty i m u).imp_right ((lt_add_of_pos_right _ pe).trans ·)
  · intro i j v m _
    have b : w < _ := outer i (wings_closed_in v.1) m
    exact ⟨b,b.trans v.2.2⟩
  intro D d wd
  obtain ⟨C,j,lo,hi⟩ := d.upper wd zw
  exact ⟨C,j,fun x b => lo x (le_of_lt b),fun x b => by rw [fixed x b,hi x (le_of_lt b)]⟩

end
end Tame.Level

end
