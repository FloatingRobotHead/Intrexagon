module

public import Intrexagon.TipRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

def Acts (g : ℝ → Strip) (D : Set ℝ) (M : Strip ≃ₜ Strip) (G : Z ≃ₜ Z) (i : ℝ) :=
  ∀ᶠ s in 𝓝[D] i, (M (g s)).2 = G (g s).2

structure CutShift (g : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ)
    (F : Set Strip) (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip)
    (z w ρ γ : ℝ) (X : Set Z) : Prop where
  lift : Align g (Icc A C) univ (Ioo z w) F (g b).2 γ ρ G M
  positive : 0 < γ
  mark : (g b).1 ∈ Ioo z w
  low : ∀ s ∈ P, (g s).2 = (g b).2 → (g s).1 < z
  first : ∀ i ∈ P, (g i).2 ∈ closedBall (g b).2 γ →
    (g i).1 < z ∨ ((g i).1 ∈ Ioo z w ∧ (g i).2 ∈ X)
  push : Clearance (g b).2 X (belowTrace g Q b z) (ErrorFootprint g P Q) γ G
  miss : G (g b).2 ∉ ErrorFootprint g P Q
  axis : ∀ x : Z, x.2 = 0 → G x = x

variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Tame.Placed.Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a d l r : ℝ}
variable {g : ℝ → Strip} {X : Set Z} {w γ ρ : ℝ}
variable {G : Z ≃ₜ Z}

theorem Acts.here (h : Acts g D M G i) (m : i ∈ D) : (M (g i)).2 = G (g i).2 :=
  h.self_of_nhdsWithin m

theorem Acts.fixed (h : Acts g D M G i) (m : Engulf.Germ G (g i).2)
    (c : ContinuousWithinAt g D i) (y : ∀ x, (M x).1 = x.1) : Still g D M i := by
  filter_upwards [h,c.snd.eventually m] with i e v using Prod.ext (y _) (e.trans v)

theorem CutShift.center (a : CutShift g A b C P Q F G M z w ρ γ X) (n : b ∈ Icc A C) :
    (M (g b)).2 = G (g b).2 :=
  (a.lift.site _ n (mem_ball_self (a.positive.trans a.lift.lt))
    (subset_closure a.mark)).2.2.self_of_nhdsWithin n

theorem CutShift.inside (a : CutShift g A b C P Q F G M z w ρ γ X)
    (v : (M (g i)).2 ∈ closedBall (g b).2 γ) : (g i).2 ∈ closedBall (g b).2 γ := by
  by_cases y : (g i).2 ∈ ball (g b).2 γ
  · exact ball_subset_closedBall y
  rwa [a.lift.outside _ y] at v

theorem CutShift.original (a : CutShift g A b C P Q F G M z w ρ γ X)
    (m : i ∈ Icc A C) (v : (M (g i)).2 ∈ closedBall (g b).2 γ) (y : (g i).1 ∉ Ioo z w)
    (c : ContinuousOn g (Icc A C)) : Still g (Icc A C) M i := by
  have n : (g i).1 ∉ closure (Ioo z w) := fun l =>
    y (a.lift.site i m (closedBall_subset_ball a.lift.lt (a.inside v)) l).2.1
  filter_upwards [(c.fst i m).eventually (isClosed_closure.isOpen_compl.mem_nhds n)]
    with t e using a.lift.off _ (fun k => e (subset_closure k))

theorem CutShift.shared (a : CutShift g A b C P Q F G M z w ρ γ X)
    (m : i ∈ Icc A C) (v : (M (g i)).2 ∈ closedBall (g b).2 γ) (y : (g i).1 ∈ Ioo z w) :
    Acts g (Icc A C) M G i :=
  (a.lift.site i m (closedBall_subset_ball a.lift.lt (a.inside v)) (subset_closure y)).2.2

theorem CutShift.out (a : CutShift g A b C P Q F G M z w ρ γ X)
    (m : i ∈ Icc A C) (v : (M (g i)).2 ∉ closedBall (g b).2 γ)
    (c : ContinuousOn g (Icc A C)) : Still g (Icc A C) M i := by
  have n : (g i).2 ∉ closedBall (g b).2 γ := by
    by_cases p : (g i).2 ∈ ball (g b).2 γ
    · exact (v (ball_subset_closedBall (a.lift.stays.mpr p))).elim
    rwa [a.lift.outside _ p] at v
  filter_upwards [(c.snd i m).eventually (isClosed_closedBall.isOpen_compl.mem_nhds n)]
    with t y using a.lift.outside _ (fun q => y (ball_subset_closedBall q))

def ParallelAt (g : ℝ → Strip) (D : Set ℝ) (M : Strip ≃ₜ Strip) (G : Z ≃ₜ Z) (i j : ℝ) :=
  (Still g D M i ∧ Still g D M j) ∨ (Acts g D M G i ∧ Acts g D M G j)

theorem CutShift.pair (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q)
    (mi : i ∈ P) (mj : j ∈ Q) (l : (g j).1 < (g i).1)
    (eq : (M (g i)).2 = (M (g j)).2) :
    ParallelAt g (Icc A C) M G i j := by
  have xi := h.first mi
  have xj := h.last mj
  have c := h.cont
  by_cases e : (M (g i)).2 ∈ closedBall (g b).2 γ
  · have v : (M (g j)).2 ∈ closedBall (g b).2 γ := eq ▸ e
    rcases a.first i mi (a.inside e) with n|⟨q,k⟩
    · exact Or.inl ⟨a.original xi e (fun x => n.not_gt x.1) c,
        a.original xj v (fun x => (l.trans n).not_gt x.1) c⟩
    have r := a.shared xi e q
    by_cases y : (g j).1 ∈ Ioo z w
    · exact Or.inr ⟨r,a.shared xj v y⟩
    have d : (g j).1 ≤ z := le_of_not_gt fun x => y ⟨x,l.trans q.2⟩
    have j0 := a.original xj v y c
    have c0 := (r.here xi).symm.trans (eq.trans (congrArg Prod.snd (j0.at_point xj)))
    obtain ⟨b,n⟩ := a.push.stays _ k ⟨j,⟨mem_insert_of_mem _ mj,d⟩,c0.symm⟩
    have o : (g i).2 ∈ ErrorFootprint g P Q := ⟨i,⟨mi,j,mj,l,b.symm.trans c0⟩,rfl⟩
    exact Or.inl ⟨r.fixed (n o) (c i xi) a.lift.height,j0⟩
  exact Or.inl ⟨a.out xi e c,a.out xj (eq ▸ e) c⟩

theorem CutShift.survives (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (mb : b ∈ Icc A C) (mi : i ∈ P) (mj : j ∈ Q)
    (l : ((M ∘ g) j).1 < ((M ∘ g) i).1) (eq : ((M ∘ g) i).2 = ((M ∘ g) j).2) :
    (g j).1 < (g i).1 ∧ (g i).2 = (g j).2 ∧
      ((M ∘ g) i).2 ≠ ((M ∘ g) b).2 ∧ ParallelAt g (Icc A C) M G i j := by
  simp only [Function.comp_apply,a.lift.height] at l eq ⊢
  have p := a.pair h mi mj l eq
  have y : (g i).2 = (g j).2 := by
    rcases p with ⟨x,y⟩|⟨x,y⟩
    · rwa [x.at_point (h.first mi),y.at_point (h.last mj)] at eq
    apply G.injective
    rwa [x.here (h.first mi),y.here (h.last mj)] at eq
  refine ⟨l,y,?_,p⟩
  rw [a.center mb]
  intro e
  have err : (g i).2 ∈ ErrorFootprint g P Q := ⟨i,⟨mi,j,mj,l,y⟩,rfl⟩
  by_cases n : (g i).2 = (g b).2
  · have z := a.low i mi n
    rw [a.lift.off _ (fun v => z.not_gt v.1)] at e
    exact a.miss (e ▸ err)
  rcases p with ⟨x,_⟩|⟨x,_⟩
  · rw [x.at_point (h.first mi)] at e
    exact a.miss (e ▸ err)
  rw [x.here (h.first mi)] at e
  exact n (G.injective e)

theorem CutShift.make (h : MarkedRanks g A b C P Q) (off : (g b).2.2 ≠ 0)
    (near : insert b P ∈ 𝓝[closure P] b)
    (side : ∀ i ∈ closure P, i ≠ b → (g i).2 = (g b).2 → i ∈ P)
    (m : (g b).1 ∈ Ioo z w) (low : ∀ i ∈ P, (g i).2 = (g b).2 → (g i).1 < z)
    (k : ∀ s ∈ visits g (Icc A C) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w)
    (tip : ∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ X)
    (plan : ∀ γ > 0, ∃ G, Clearance (g b).2 X (belowTrace g Q b z) (ErrorFootprint g P Q) γ G ∧
      G (g b).2 ∉ ErrorFootprint g P Q)
    (safe : ∀ᶠ v in 𝓝 (g b).2, ∀ y ∈ Ioo z w, (y,v) ∉ F) (pd : 0 < d) :
    ∃ G M ρ γ, CutShift g A b C P Q F G M z w ρ γ X ∧ γ < d := by
  have sub := closure_minimal h.tk.first isClosed_Icc
  have cp := isCompact_Icc.of_isClosed_subset isClosed_closure sub
  obtain ⟨l,a,first⟩ := tip_disk (V := Iio z) cp (h.tk.cont.mono sub) isOpen_Iio m
    (fun i v n e => low _ (side i v n e) e) (tip.filter_mono (nhdsWithin_le_of_mem near))
  obtain ⟨γ,ρ,G,M,p,d0,y,e,H,o⟩ := lift_tip h.tk.cont k plan safe a (lt_min (abs_pos.mpr off) pd)
  obtain ⟨s,t⟩ := lt_min_iff.mp e
  refine ⟨G,M,ρ,γ,⟨p,d0,m,low,fun _ v a => first _ (subset_closure v)
    (closedBall_subset_ball y a),H,o,?_⟩,t⟩
  intro x u
  apply H.support
  rw [Prod.dist_eq,Real.dist_eq (x := x.2),u,zero_sub,abs_neg]
  exact s.le.trans (le_max_right _ _)

theorem shift_exists (h : PreparedTip J K p L t R A b C f g P Q Y F)
    (pos : 0 < δ) :
    ∃ G M z w ρ γ X, CutShift g A b C P Q F G M z w ρ γ X ∧ G (g t).2 = (g t).2 ∧ Stack.Small M δ := by
  obtain ⟨z,w,m,low,k,safe⟩ := h.room
  obtain ⟨X,tip,plan⟩ := h.zone m.1 low h.weak.small
  obtain ⟨_,_,_,e,_⟩ := (Tip.intervals h.frame).1
  have sub := closure_minimal (subset_insert b P) (show IsClosed (insert b P) by rw [e]; exact isClosed_Icc)
  obtain ⟨G,M,ρ,γ,s,r⟩ := CutShift.make h.frame.ranked h.off (mem_of_superset self_mem_nhdsWithin sub)
    (fun _ v n _ => (sub v).resolve_left n) m low k tip plan safe
    (lt_min (half_pos pos) (dist_pos.mpr h.apart))
  obtain ⟨x,y⟩ := lt_min_iff.mp r
  exact ⟨G,M,_,_,_,_,X,s,s.push.support _ y.le,s.lift.size pos x.le⟩

end
end Tame.Clear

end
