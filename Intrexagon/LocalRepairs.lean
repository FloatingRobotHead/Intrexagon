module

public import Intrexagon.PairExhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

variable {A : Strip ≃ₜ Strip}

structure Repair (f : ℝ → Strip) (I P Q : Set ℝ) (b δ : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id (wall (f b).2 δ)
  thin : ∀ v, Thin (M ∘ f) I v
  frame : FramedErrors (M ∘ f) I P Q
  clear : ((M ∘ f) b).2 ∉ ErrorFootprint (M ∘ f) P Q

def Repairable (f : ℝ → Strip) (L l r R b : ℝ) :=
  ∀ δ > 0, ∃ M, Repair f (Icc L R) (Ioo l r) (wings L l r R) b δ M

theorem MiddleData.repair_clear (h : MiddleData J K p L l t r R f)
    (n : (f b).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) : Repairable f L l r R b :=
  fun _ _ => ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => rfl,fun _ _ => rfl,h.frame.thin,h.weak.framed,n⟩

def SameColumn (A M : Strip ≃ₜ Strip) (u : Z) : Prop :=
  ∀ x : Strip, (A x).2 = u → A =ᶠ[𝓝 x] M

theorem supported_last (h : EqOn N id (wall v δ)) (n : u ∉ closedBall v δ) :
    SameColumn (M.trans N) M u := by
  intro x e
  have y : (N (M x)).2 ∉ closedBall v δ := e.symm ▸ n
  filter_upwards [((M.trans N).continuous.snd.tendsto x).eventually
    (isClosed_closedBall.isOpen_compl.mem_nhds y)] with z k
  apply N.injective
  exact h (show N (M z) ∈ wall v δ from fun a => k (ball_subset_closedBall a))

theorem supported_commute (a : EqOn M id (wall u δ)) (b : EqOn N id (wall v δ))
    (d : Disjoint (closedBall u δ) (closedBall v δ)) : M.trans N = N.trans M := by
  have h : Equiv.Perm.Disjoint N.toEquiv M.toEquiv := by
    intro x
    by_cases y : x.2 ∈ ball v δ
    · exact .inr (a (fun m => disjoint_left.mp d (ball_subset_closedBall m) (ball_subset_closedBall y)))
    exact .inl (b y)
  ext x : 1
  exact Equiv.congr_fun h.commute.eq x

theorem SameColumn.here (e : SameColumn A M u) {x} (k : (A x).2 = u) :
    A x = M x := (e _ k).self_of_nhds

theorem SameColumn.errors (e : SameColumn A M u) (k : u ∈ ErrorFootprint (A ∘ f) P Q) :
    u ∈ ErrorFootprint (M ∘ f) P Q := by
  obtain ⟨i,⟨a,j,b,h,t⟩,m⟩ := k
  have x := e.here m
  have y := e.here (t.symm.trans m)
  simp only [Function.comp_apply,x,y] at h t m
  exact ⟨i,⟨a,j,b,h,t⟩,m⟩

theorem SameColumn.cone (e : SameColumn A M u)
    (c : ContinuousOn f I) (mi : i ∈ I) (mj : j ∈ I)
    (p : (A (f i)).2 = u) (q : (A (f j)).2 = u)
    (h : Framed (M ∘ f) I i j) : Framed (A ∘ f) I i j := by
  obtain ⟨H,m,pos,y⟩ := h
  refine ⟨H,m,pos,?_⟩
  rw [nhdsWithin_prod_eq] at y ⊢
  filter_upwards [Filter.Eventually.prod_mk ((c j mj).eventually (e _ q))
    ((c i mi).eventually (e _ p)),y] with x w g
  simpa only [Clear.Missing,Function.comp_apply,w.1,w.2] using g

theorem SameColumn.branch (a : EqOn M id (wall u δ)) (b : EqOn N id (wall v δ))
    (d : Disjoint (closedBall u δ) (closedBall v δ)) (z) :
    SameColumn (M.trans N) M z ∨ SameColumn (M.trans N) N z := by
  by_cases k : z ∈ closedBall v δ
  · right
    rw [supported_commute a b d]
    exact supported_last a (disjoint_left.mp d.symm k)
  exact .inl (supported_last b k)

theorem frame_branch (k : Pieces f I P Q)
    (s : ∀ z, SameColumn A M z ∨ SameColumn A N z)
    (m : FramedErrors (M ∘ f) I P Q) (n : FramedErrors (N ∘ f) I P Q) :
    FramedErrors (A ∘ f) I P Q := by
  have inc (u) (h : u ∈ ErrorFootprint (A ∘ f) P Q) :
      u ∈ ErrorFootprint (M ∘ f) P Q ∪ ErrorFootprint (N ∘ f) P Q :=
    (s u).imp (fun a => a.errors h) (fun a => a.errors h)
  obtain ⟨K,o,g⟩ := thin_join m.small n.small
  refine ⟨⟨K,o,fun _ h => g (inc _ h)⟩,?_,fun u h => (inc _ h).elim (m.off u) (n.off u)⟩
  intro i a j b l e
  have z (G : Strip ≃ₜ Strip) (y : SameColumn A G (A (f i)).2)
      (w : FramedErrors (G ∘ f) I P Q) : Framed (A ∘ f) I i j := by
    have x := y.here (x := f i) rfl
    have r := y.here e.symm
    refine y.cone k.cont (k.first a) (k.last b) rfl e.symm (w.cones _ a _ b ?_ ?_)
    · simpa only [Function.comp_apply,x,r] using l
    simpa only [Function.comp_apply,x,r] using e
  exact (s _).elim (fun y => z M y m) (fun y => z N y n)

theorem thin_branch (d : OrdConnected I)
    (s : ∀ z, SameColumn A M z ∨ SameColumn A N z)
    (m : ∀ v, Thin (M ∘ f) I v) (n : ∀ v, Thin (N ∘ f) I v) :
    ∀ v, Thin (A ∘ f) I v := by
  intro v
  rcases s v with a|a
  · exact (m v).of_subset d fun _ _ e => (congrArg Prod.snd (a.here e)).symm.trans e
  exact (n v).of_subset d fun _ _ e => (congrArg Prod.snd (a.here e)).symm.trans e

theorem Repair.first (m : Repair f I P Q b δ M) (n : Repair f I P Q c δ N)
    (d : Disjoint (closedBall (f b).2 δ) (closedBall (f c).2 δ)) (p : 0 < δ) :
    ((M.trans N ∘ f) b).2 ∉ ErrorFootprint (M.trans N ∘ f) P Q := by
  have v := (wall_invariant m.fixed (f b)).mpr (mem_ball_self p)
  have w := disjoint_left.mp d (ball_subset_closedBall v)
  have u : N (M (f b)) = M (f b) := n.fixed (fun y => w (ball_subset_closedBall y))
  intro k
  have y : (N (M (f b))).2 ∉ closedBall (f c).2 δ := by rwa [u]
  have a := (supported_last (M := M) n.fixed y).errors k
  rw [u] at a
  exact m.clear a

theorem PairFrame.of_repairs (h : PairFrame f L l r R) (d : (f l).2 ≠ (f r).2)
    (a : Repairable f L l r R l) (b : Repairable f L l r R r) : OpenLow f L l r R := by
  apply OpenLow.seq
  intro ε pe
  obtain ⟨δ,p,q⟩ := exists_between (half_pos (lt_min pe (dist_pos.mpr d)))
  obtain ⟨M,m⟩ := a δ p
  obtain ⟨N,n⟩ := b δ p
  have u := (lt_min_iff.mp (show δ+δ < min ε (dist (f l).2 (f r).2) by linarith))
  have sep : Disjoint (closedBall (f l).2 δ) (closedBall (f r).2 δ) := by
    apply disjoint_left.mpr
    intro z v w
    exact u.2.not_ge ((dist_triangle_left _ _ _).trans (add_le_add
      (mem_closedBall.mp v) (mem_closedBall.mp w)))
  have s := SameColumn.branch m.fixed n.fixed sep
  have k := h.moved (thin_branch ordConnected_Icc s m.thin n.thin)
  refine ⟨M.trans N,m.approx.trans n.approx,?_,
    k.framed (frame_branch h.pieces s m.frame n.frame) (m.first n sep p) ?_⟩
  · intro x
    by_cases y : x.2 ∈ ball (f l).2 δ
    · have v := (wall_invariant m.fixed x).mpr y
      have r : N (M x) = M x := n.fixed (fun w => disjoint_left.mp sep
        (ball_subset_closedBall v) (ball_subset_closedBall w))
      rw [Homeomorph.trans_apply,r]
      exact (wall_small m.fixed m.height p x).trans u.1
    rw [Homeomorph.trans_apply,show M x = x from m.fixed y]
    exact (wall_small n.fixed n.height p x).trans u.1
  rw [supported_commute m.fixed n.fixed sep]
  exact n.first m sep.symm p

end
end Tame.Level

end
