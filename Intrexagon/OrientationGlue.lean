module

public import Intrexagon.OrientationSurface

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {U V D : Set R3} {A : Piece} {f g : R3 → R3} {r t s : ℝ}
variable {S : Set R3} {φ ψ : R3 → ℝ} {h k : R3 → R3}

def Trace (f : R3 → R3) (φ : R3 → ℝ) (x : R3) (s : ℝ) : Prop :=
  ∃ D, IsOpen D ∧ x ∈ D ∧ ∃ h, Extension f φ h D ∧ HasSign h D s

theorem Trace.near (p : Trace f φ x s) : ∀ᶠ y in 𝓝 x, Trace f φ y s := by
  obtain ⟨D,o,m,w⟩ := p
  filter_upwards [o.mem_nhds m] with y l
  exact ⟨D,o,l,w⟩

theorem Trace.congr (p : Trace f φ x s) (m : x ∈ cube)
    (e : f =ᶠ[𝓝[cube] x] g) (w : φ =ᶠ[𝓝 (f x)] ψ) : Trace g ψ x s := by
  obtain ⟨D,o,i,h,a,b⟩ := p
  have c := a.cont.continuousAt (o.mem_nhds i)
  rw [← a.trace x i m] at w
  obtain ⟨U,q,t,r⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds i)
    (inter_mem (eventually_nhdsWithin_iff.mp e) (c.tendsto.eventually w)))
  have d := q.trans inter_subset_left
  refine ⟨U,t,r,h,⟨a.cont.mono d,a.inj.mono d,a.pl.mono d,?_,?_⟩,b.mono d⟩
  · exact fun _ y n => (a.trace _ (d y) n).trans ((q y).2.1 n)
  exact fun _ y => ((q y).2.2 : φ _ = ψ _).symm.trans (a.sides _ (d y))

theorem overlap (j : D ∈ 𝓝 x) (c : ContinuousOn h D) (p : Form D h)
    (a : HasSign h D s) (b : HasSign k D t) (e : h =ᶠ[𝓝 x] k) : s = t := by
  obtain ⟨y,⟨l,m⟩,A,r⟩ := regular c p e.eventually_nhds j
  exact (a _ m A r).symm.trans (b _ m A ((show h =ᶠ[𝓝 y] k from l).symm.trans r))

theorem mismatch (a : Extension f φ h D) (b : Extension f φ k D)
    (i : x ∈ D) (j : y ∈ D) (p : ‖x‖ ≤ 1) (q : 1 < ‖y‖) : h x ≠ k y := by
  intro e
  have t := a.sides x i
  rw [e,b.sides _ j,side,side,dir_neg (sub_neg.mpr q)] at t
  rcases p.eq_or_lt with l|l
  · rw [l,sub_self,dir_zero] at t
    norm_num at t
  rw [dir_pos (sub_pos.mpr l)] at t
  norm_num at t

theorem glue (a : Extension f φ h D) (b : Extension f φ k D)
    [∀ z : R3, Decidable (z ∈ closedBall (0:R3) 1)] :
    Extension f φ ((closedBall (0:R3) 1).piecewise h k) D := by
  have l (x) : x ∈ closedBall (0:R3) 1 ↔ ‖x‖ ≤ 1 := by simp
  constructor
  · apply ContinuousOn.piecewise _ (a.cont.mono inter_subset_left) (b.cont.mono inter_subset_left)
    rw [frontier_closedBall _ one_ne_zero]
    exact fun _ t => (a.trace _ t.1 t.2).trans (b.trace _ t.1 t.2).symm
  · intro x i y j e
    unfold Set.piecewise at e
    split_ifs at e with p q q
    · exact a.inj i j e
    · exact (mismatch a b i j ((l x).mp p) (lt_of_not_ge (mt (l y).mpr q)) e).elim
    · exact (mismatch a b j i ((l y).mp q) (lt_of_not_ge (mt (l x).mpr p)) e.symm).elim
    exact b.inj i j e
  · exact a.pl.either b.pl fun _ _ => by unfold Set.piecewise; split <;> simp
  · intro y i j
    unfold Set.piecewise
    split
    · exact a.trace _ i j
    exact b.trace _ i j
  intro y i
  unfold Set.piecewise
  split
  · exact a.sides _ i
  exact b.sides _ i

theorem Trace.unique (m : x ∈ cube) (p : Trace f φ x s) (q : Trace f φ x t) : s = t := by
  classical
  obtain ⟨U,o,i,h,a,l⟩ := p
  obtain ⟨V,z,j,k,b,r⟩ := q
  obtain ⟨δ,w,u⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds i) (z.mem_nhds j))
  have sub := u.trans inter_subset_left
  have sup := u.trans inter_subset_right
  let C := closedBall (0:R3) 1
  let g := C.piecewise h k
  have v : Extension f φ g (ball x δ) := glue (a.mono sub) (b.mono sup)
  obtain ⟨e,_,d⟩ := chart v.cont v.pl v.inj isOpen_ball (convex_ball _ _) (nonempty_ball.mpr w)
  have y := (signed_side x).1 m
  obtain ⟨b₁,f₁,m₁⟩ := (y.2.1.and_eventually (ball_mem_nhds x w)).exists
  obtain ⟨b₂,f₂,m₂⟩ := (y.2.2.and_eventually (ball_mem_nhds x w)).exists
  have p : ‖b₁‖ < 1 := sub_pos.mp (lt_of_not_ge fun h =>
    zero_lt_one.not_ge (f₁ ▸ (show side b₁ ≤ 0 from Sides.dir_nonpos.mpr h)))
  have q : 1 < ‖b₂‖ := sub_neg.mp (lt_of_not_ge fun h =>
    (neg_neg_of_pos zero_lt_one).not_ge (f₂ ▸ (show 0 ≤ side b₂ from Sides.dir_nonneg.mpr h)))
  have eq : e = s := by
    apply overlap (isOpen_ball.mem_nhds m₁) v.cont v.pl d (l.mono sub)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds p)] with y h'
    exact Set.piecewise_eq_of_mem C h k (by simpa [C] using (le_of_lt h'))
  rw [← eq]
  apply overlap (isOpen_ball.mem_nhds m₂) v.cont v.pl d (r.mono sup)
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds q)] with y h'
  exact Set.piecewise_eq_of_notMem C h k (by simpa [C] using (not_le_of_gt h'))

theorem orientation (p : Param f S) (q : ∀ y, Signed S φ y) :
    ∃ s, s ≠ 0 ∧ ∀ x ∈ cube, Trace f φ x s := by
  have d (x) (m : x ∈ cube) : ∃ s, s ≠ 0 ∧ Trace f φ x s := by
    obtain ⟨D,r,h,a⟩ := extend p q m
    obtain ⟨δ,w,k⟩ := Metric.mem_nhds_iff.mp r
    have b := a.mono k
    obtain ⟨s,t,e⟩ := chart b.cont b.pl b.inj isOpen_ball (convex_ball _ _) (nonempty_ball.mpr w)
    exact ⟨s,t,_,isOpen_ball,mem_ball_self w,h,b,e⟩
  have u := top_mem (inner_slab zero_inner)
  obtain ⟨s,t,j⟩ := d _ u
  refine ⟨s,t,fun x m => ?_⟩
  obtain ⟨r,_,l⟩ := d _ m
  rw [propagate (R := Trace f φ) cube_connected (fun y n => (d y n).imp fun _ z => z.2)
    (fun _ n _ _ => Trace.unique n) (fun _ _ _ v => v.near.filter_mono nhdsWithin_le_nhds)
    u m j l]
  exact l

end
end Tame.Orientation

end
