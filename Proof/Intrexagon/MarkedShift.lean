module

public import Intrexagon.MarkedGerm
public import Intrexagon.MadeBump

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace U] {D A : Set U}

omit [NormedSpace ℝ U] [NormedSpace ℝ V] [ProperSpace U] in
def StableAt (F : ℕ → U ≃ₜ V) (f : U ≃ₜ V) (x : U) : Prop :=
  ∃ E ∈ 𝓝 x, ∀ᶠ n in atTop, EqOn (F n) f E

omit [NormedSpace ℝ V] in
theorem Settles.shift (s : Settles F f) (a : A.Finite) (o : IsOpen D) (i : A ⊆ D) :
    ∃ (L : U ≃ₜ U) (K : Set U), Made L ∧ IsCompact K ∧ K ⊆ D ∧ EqOn L id Kᶜ ∧
      ∀ x ∈ A, StableAt F f (L x) := by
  induction A, a using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl _,∅,made_refl _,isCompact_empty,empty_subset _,fun _ _ => rfl,
      fun _ b => (notMem_empty _ b).elim⟩
  | @insert x A n a ih =>
    obtain ⟨H,K,m,k,b,v,q⟩ := ih (subset_trans (subset_insert x A) i)
    have z : H x ∈ D ∩ (H '' A)ᶜ :=
      ⟨fixed_outside (v.mono (compl_subset_compl.mpr b)) (i (mem_insert _ _)),
       fun h => n (H.injective.mem_set_image.mp h)⟩
    obtain ⟨r,p,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((o.inter (a.image H).isClosed.isOpen_compl).mem_nhds z)
    obtain ⟨W,j,w,⟨y,h⟩,t⟩ := s _ isOpen_ball (nonempty_ball.mpr p)
    obtain ⟨G,g,l,fixed⟩ := bump (mem_ball.mp (j h))
    refine ⟨H.trans G,K ∪ closedBall (H x) r,m.trans g,k.union (isCompact_closedBall _ _),
      union_subset b (u.trans inter_subset_left),?_,?_⟩
    · intro y hy
      rw [Homeomorph.trans_apply,show H y = y from v (fun e => hy (.inl e))]
      exact fixed _ fun d => hy (.inr (ball_subset_closedBall d))
    intro d hd
    rcases hd with rfl|dA
    · rw [Homeomorph.trans_apply,l]
      exact ⟨W,w.mem_nhds h,t⟩
    rw [Homeomorph.trans_apply, fixed _ (show H d ∉ ball (H x) r from
      fun e => (u (ball_subset_closedBall e)).2 (mem_image_of_mem _ dA))]
    exact q d dA

end
end Tame.PL

end
