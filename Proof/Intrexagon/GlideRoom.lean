module

public import Intrexagon.GlideRadius

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a b d : ℝ} {ρ : ℝ → ℝ} {A : Set Z}

structure Route (f : ℝ → Strip) (I D H : Set ℝ) (t : ℝ) (v : Z) : Prop where
  compact : IsCompact I
  moving : IsCompact D
  fixed : IsCompact H
  cover : D ∪ H = I
  pin : t ∈ H
  meet : ∀ i ∈ D, i ∈ H → i = t
  cont : ContinuousOn f I
  near : ∀ i ∈ I, ContinuousAt f i
  inj : InjOn f I
  visits : ∀ i ∈ D, i ≠ t → (f i).2 = (f t).2 → (f t).1 < (f i).1
  local_safe : ∀ i ∈ D, (f t).1 < (f i).1 → (f i).2 = (f t).2 →
    ∀ j ∈ I, (f j).2 = (f t).2 →
      ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((i,j),(0:ℝ)), Safe f (f t).2 v q.1.1 q.1.2 q.2

theorem Route.sub (r : Route f I D H t v) : D ⊆ I := r.cover ▸ subset_union_left
theorem Route.held (r : Route f I D H t v) : H ⊆ I := r.cover ▸ subset_union_right

def ClearRadius (f : ℝ → Strip) (I D H : Set ℝ) (t : ℝ) (v : Z) (ρ : ℝ → ℝ) :=
  ∀ i ∈ D, (f t).1 < (f i).1 → dist (f i).2 (f t).2 ≤ ρ (f i).1 →
    ρ (f i).1 < infDist (f i) (f '' H) ∧
      ∀ j ∈ I, ∀ d ∈ Icc 0 (ρ (f i).1), Safe f (f t).2 v i j d

theorem Route.room (r : Route f I D H t v) :
    ∃ A ρ, Radius A (f t).1 ρ ∧ ClearRadius f I D H t v ρ := by
  let U := (f t).2
  let P := {q : (ℝ × ℝ) × ℝ | Safe f U v q.1.1 q.1.2 q.2}
  let F := ((D ×ˢ I) ×ˢ Icc (0:ℝ) 1)
  let X := F ∩ (interior P)ᶜ
  let g := fun q : (ℝ × ℝ) × ℝ => (-(f q.1.1).1,max (dist (f q.1.1).2 U) q.2)
  let b := fun i => (-(f i).1,max (dist (f i).2 U) (infDist (f i) (f '' H)))
  let A := insert (-(f t).1,(0:ℝ)) ((g '' X) ∪ b '' D)
  have kx : IsCompact X := ((r.moving.prod r.compact).prod isCompact_Icc).inter_right
    isOpen_interior.isClosed_compl
  have cx : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => f q.1.1) X :=
    r.cont.comp continuous_fst.fst.continuousOn (fun _ m => r.sub m.1.1.1)
  have cg : ContinuousOn g X := cx.fst.neg.prodMk fun _ m =>
    ((cx.snd _ m).dist continuousWithinAt_const).max continuous_snd.continuousWithinAt
  have cd := r.cont.mono r.sub
  have cb : ContinuousOn b D := cd.fst.neg.prodMk fun _ m =>
    ((cd.snd _ m).dist continuousWithinAt_const).max
      ((continuous_infDist_pt _).comp_continuousOn cd _ m)
  have cp : IsCompact A :=
    ((kx.image_of_continuousOn cg).union (r.moving.image_of_continuousOn cb)).insert _
  have avoid (z) (l : (f t).1 < z) : (-z,0) ∉ A := by
    rintro (e|⟨⟨⟨i,j⟩,d⟩,⟨⟨⟨mi,mj⟩,md⟩,q⟩,e⟩|⟨i,mi,e⟩)
    · exact l.ne' (neg_injective (congrArg Prod.fst e))
    · simp only [g,Prod.mk.injEq,neg_inj] at e
      have a := max_le_iff.mp e.2.le
      have eq := dist_le_zero.mp a.1
      have eq' := le_antisymm a.2 md.1
      subst d
      apply q
      apply mem_interior_iff_mem_nhds.mpr
      by_cases h : (f j).2 = U
      · exact r.local_safe i mi (l.trans_eq e.1.symm) eq j mj h
      have n : ∀ᶠ w in 𝓝 ((i,j),(0:ℝ)), (f w.1.2).2 ≠ (f w.1.1).2 + w.2 • v := by
        have x := (r.near i (r.sub mi)).comp_of_eq (continuous_fst.fst.continuousAt
          (x := ((i,j),(0:ℝ)))) rfl
        have y := (r.near j mj).comp_of_eq (continuous_fst.snd.continuousAt
          (x := ((i,j),(0:ℝ)))) rfl
        have t := (y.snd.sub (x.snd.add
          (continuous_snd.continuousAt.smul (continuousAt_const (y:=v))))).tendsto
        have t' := t.eventually_ne (show _ ≠ (0:Z) from sub_ne_zero.mpr
          (by simpa [Function.comp_apply,eq] using h))
        exact t'.mono fun _ a => sub_ne_zero.mp a
      exact n.mono fun _ u _ _ e => (u e).elim
    simp only [b,Prod.mk.injEq,neg_inj] at e
    have a := max_le_iff.mp e.2.le
    have cf := r.fixed.image_of_continuousOn (r.cont.mono r.held)
    have n : f i ∈ f '' H := by
      by_contra h
      exact a.2.not_gt ((cf.isClosed.notMem_iff_infDist_pos ⟨_,mem_image_of_mem f r.pin⟩).mp h)
    obtain ⟨j,mj,k⟩ := n
    have u := r.inj (r.held mj) (r.sub mi) k
    exact (l.trans_eq e.1.symm).ne (congrArg (fun i => (f i).1) (r.meet i mi (u ▸ mj)).symm)
  obtain ⟨ρ,s⟩ := radius_exists cp (a:=(f t).1) (Or.inl rfl) avoid
  refine ⟨A,ρ,s,?_⟩
  intro i mi lt u
  constructor
  · have y := s.safe _ lt _ (le_max_of_le_left dist_nonneg) (Or.inr (Or.inr (mem_image_of_mem b mi)))
    exact (lt_max_iff.mp y).resolve_left u.not_gt
  intro j mj d md
  by_contra n
  have mx : ((i,j),d) ∈ X :=
    ⟨⟨⟨mi,mj⟩,md.1,md.2.trans (s.bound _)⟩,fun h => n (interior_subset h)⟩
  exact (s.safe _ lt _ (le_max_of_le_left dist_nonneg)
    (Or.inr (Or.inl (mem_image_of_mem g mx)))).not_ge (max_le u md.2)

end
end Tame.Angle

end
