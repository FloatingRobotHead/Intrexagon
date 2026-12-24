module

public import Intrexagon.TransMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

structure Shield (U : Set R3) (r : ℝ) (f : R3 → ℝ) : Prop where
  pl : Form univ f
  lip : ∀ x y, |f x - f y| ≤ dist x y
  bound : ∀ x, f x ∈ Icc 0 r
  off : ∀ x ∉ U, f x = 0

variable {K U V : Set R3} {d r : ℝ} {f g : R3 → ℝ}

theorem Shield.join (a : Shield U r f) (b : Shield U r g) :
    Shield U r (fun x => max (f x) (g x)) := by
  refine ⟨a.pl.mx b.pl,fun x y => ?_,fun x => ?_,fun x m => ?_⟩
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (a.lip x y) (b.lip x y))
  · exact ⟨le_max_of_le_left (a.bound x).1,max_le (a.bound x).2 (b.bound x).2⟩
  simp [a.off _ m,b.off _ m]

theorem tent (t : 0 < r) (z : R3) (m : ball z (2*r) ⊆ U) :
    ∃ f, Shield U r f ∧ ∀ y ∈ ball z r, f y = r := by
  let f (x) := min r (max 0 (2*r - dist x z))
  have h : Form univ (fun x => dist x z) := by
    simp only [dist_eq_norm]
    exact ((Writes.ident univ id).sub (Writes.const univ id z)).norm3
  refine ⟨f,⟨(Writes.const univ id r).mn ((Writes.const univ id 0).mx
    ((Writes.const univ id (2*r)).sub h)),?_,?_,?_⟩,?_⟩
  · intro x y
    unfold f
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [sub_sub_sub_cancel_left]
    exact (abs_dist_sub_le _ _ _).trans_eq (dist_comm _ _)
  · exact fun x => ⟨le_min t.le (le_max_left _ _),min_le_left _ _⟩
  · intro x b
    have k : 2*r ≤ dist x z := le_of_not_gt (fun i => b (m i))
    exact (congrArg (min r) (max_eq_left (sub_nonpos.mpr k))).trans (min_eq_right t.le)
  intro y a
  exact min_eq_left (le_max_of_le_right (by linarith [mem_ball.mp a]))

theorem tents (p : 0 < r) {A : Set R3} (h : A.Finite) (m : ∀ x ∈ A, ball x (2*r) ⊆ U) :
    ∃ f, Shield U r f ∧ ∀ y ∈ ⋃ x ∈ A, ball x r, f y = r := by
  induction A,h using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => 0,⟨Writes.const _ _ _,by simp,
      fun _ => ⟨le_rfl,p.le⟩,fun _ _ => rfl⟩,by simp⟩
  | @insert z A _ _ ih =>
    obtain ⟨f,a,q⟩ := ih (fun x i => m x (mem_insert_of_mem _ i))
    obtain ⟨g,b,t⟩ := tent p z (m z (mem_insert _ _))
    refine ⟨_,a.join b,fun y i => ?_⟩
    rw [biUnion_insert] at i
    rcases i with i|i
    · exact (congrArg (max (f y)) (t _ i)).trans (max_eq_right (a.bound _).2)
    rw [q _ i,max_eq_left (b.bound _).2]

theorem shield (k : IsCompact K) (o : IsOpen U) (m : K ⊆ U) :
    ∃ r > 0, ∃ V f, IsOpen V ∧ K ⊆ V ∧ Shield U r f ∧ ∀ y ∈ V, f y = r := by
  obtain ⟨d,t,s⟩ := k.exists_thickening_subset_open o m
  let r := d/2
  have p : 0 < r := half_pos t
  obtain ⟨A,sub,h,cover⟩ := k.elim_finite_subcover_image (b := K) (c := fun x => ball x r)
    (fun _ _ => isOpen_ball) (fun x l => mem_iUnion₂.mpr ⟨x,l,mem_ball_self p⟩)
  obtain ⟨f,b,c⟩ := tents p h fun x hx y hy => s (mem_thickening_iff.mpr
    ⟨x,sub hx,(mem_ball.mp hy).trans_eq (by unfold r; ring)⟩)
  exact ⟨r,p,_,f,isOpen_biUnion fun _ _ => isOpen_ball,cover,b,c⟩

theorem Shield.translate (q : Shield U r f) (a : ∀ x ∈ V, f x = r) (t : 0 < r)
    {v : R3} (h : ‖v‖ < r) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ EqOn E id Uᶜ ∧ (∀ x ∈ V, E x = x+v) ∧
      (∀ x, dist (E x) x ≤ ‖v‖) ∧ (∀ x, ∃ u ∈ Icc (0:ℝ) 1, E x = x + u • v) := by
  obtain ⟨E,p,e⟩ := move q.pl q.lip t q.bound v h
  have b (x) : f x / r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (q.bound x).1 t.le,(div_le_one t).mpr (q.bound x).2⟩
  refine ⟨E,p,fun x m => ?_,fun x m => ?_,fun x => ?_,fun x => ⟨_,b x,e x⟩⟩
  · simp [e,q.off x m]
  · rw [e,a _ m,div_self t.ne',one_smul]
  rw [e,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (b x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (b x).2

end
end Tame.Transverse

end
