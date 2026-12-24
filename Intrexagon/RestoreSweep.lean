module

public import Intrexagon.TrimSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y l r : ℝ} {f g : ℝ → Strip} {I D B : Set ℝ} {F : Set Strip}
  {ε : ℝ} {N : Strip ≃ₜ Strip} {u v : Z}

variable {S : ℝ → ℝ → Prop} {X O : Set Z} {A C : Strip ≃ₜ Strip}

theorem restore_mask (c : ContinuousOn f I)
    (t : Sweep (A ∘ f) I S F O (closure (bad (A ∘ f) I S) ∩ closure O) C)
    (far : O ⊆ (ball u (ε/2))ᶜ)
    (agree : OutsideAgree A N u (ε/2)) (k : RigidPairs f I S N) :
    RigidPairs f I S (N.trans C) := by
  intro i mi j mj s eq
  have hit : (C (N (f i))).2 ∉ closure O := by
    intro h
    have same (x) (m : (C (N x)).2 ∈ closure O) : N x = A x := by
      apply agree.symm
      apply closure_minimal far isOpen_ball.isClosed_compl
      by_contra z
      exact z (by rwa [t.outside _ (fun w => z (subset_closure w))] at m)
    have e₁ := same (f i) h
    have e₂ := same (f j) (eq ▸ h)
    have b : (C (N (f i))).2 ∈ bad (C ∘ (A ∘ f)) I S :=
      ⟨_,mi,_,mj,s,by simp only [Function.comp_apply,← e₁],by
        simp only [Function.comp_apply,← e₂]; exact eq.symm⟩
    exact (t.reduces b).2 ⟨subset_closure (t.reduces b).1,h⟩
  have ex := t.outside (N (f i)) (fun m => hit (subset_closure ((stays_in_patch t.outside).mpr m)))
  have ey := t.outside (N (f j)) (fun m => hit (eq.symm ▸ subset_closure ((stays_in_patch t.outside).mpr m)))
  simp only [Homeomorph.trans_apply,ex,ey] at eq hit
  have still (s) (m : s ∈ I) (r : (N (f s)).2 ∉ closure O) : Still (N ∘ f) I C s := by
    filter_upwards [((N.continuous.comp_continuousOn c).snd _ m).eventually
      (isClosed_closure.isOpen_compl.mem_nhds r)] with j y using t.outside _ (fun k => y (subset_closure k))
  obtain ⟨x,y⟩ := k _ mi _ mj s eq
  exact ⟨x.trans (still _ mi hit),y.trans (still _ mj (by rwa [← eq]))⟩

theorem Restorable.swept (a : Restorable f I S F u A) (c : ContinuousOn f I)
    (ord : OrdConnected I) (sw : Sweep (A ∘ f) I S F O X C)
    (r : ∀ ε > 0, ∃ D N, Sweep (A ∘ f) I S F D (closure (bad (A ∘ f) I S) ∩ closure D) N ∧
      OutsideAgree C N u ε ∧ D ⊆ (ball u (ε/2))ᶜ) : Restorable f I S F u (A.trans C) := by
  refine ⟨a.toHorizontal.trans ⟨sw.approx,sw.height,sw.fixed⟩,sw.thin a.thin ord,?_⟩
  intro ε p
  obtain ⟨D,B,t,eq,far⟩ := r _ p
  obtain ⟨N,n,g,th,k⟩ := a.restore _ (half_pos p)
  have ht (v) : Thin ((N.trans B) ∘ f) I v := by
    by_cases y : v ∈ D
    · apply (t.thin a.thin ord v).of_subset ord
      intro i _ e
      have z : (N (f i)).2 ∈ D := (stays_in_patch t.outside).mp (e.symm ▸ y)
      exact (congrArg (fun x => (B x).2) (g.symm (far z))).symm.trans e
    apply (th v).of_subset ord
    intro i _ e
    have z : (N (f i)).2 ∉ D := fun b => y (e ▸ (stays_in_patch t.outside).mpr b)
    exact (congrArg Prod.snd (t.outside _ z)).symm.trans e
  refine ⟨_,n.trans ⟨t.approx,t.height,t.fixed⟩,?_,ht,restore_mask c t far g k⟩
  intro x m
  have q : C (A x) = B (A x) := eq m
  have l : (A x).2 ∉ ball u (ε/2) := by
    intro v
    have out := t.outside (A x) (fun y => far y v)
    exact m (by rw [Homeomorph.trans_apply,q,out]; exact ball_subset_ball (half_le_self p.le) v)
  exact q.trans (congrArg B (g l))

end
end Tame.Level

end
