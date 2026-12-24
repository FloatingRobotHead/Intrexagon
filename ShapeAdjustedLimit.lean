module

public import ShapeLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Filter Split
noncomputable section
variable {K : Knot} {D : ConeTest K} {f : Schedule D.τ} {L : Time → PairLevel}

theorem AdjustedMoves.contact_limit (resp : D.AdjustedMoves f L) (cl : Continuous L)
    (H : ℝ → FrameField)
    (ch : ∀ i, Continuous (fun x : ℝ × StageFrame × ℝ => H x.1 i x.2))
    (size : ∀ i y, ∀ r ∈ Icc 0 (lastStation K), ‖H 0 i (y,r)‖ < D.η)
    (Q : StageFrame → ℝ) (cq : Continuous Q)
    (neg : ∀ v, Q (0,v) < 0) (pos : ∀ v, 0 < Q (1,v)) :
    ∃ (u : Time) (z : TestPoint D.τ),
      (z ∈ (D.vary f (L u)).shifted (observed (H 0) u) 1 ∧ Q (u,vertices K D.w z.1) = 0) ∧
      ∃ᶠ p : ℝ × Time × TestPoint D.τ in 𝓝 (0,u,z), 0 < p.1 ∧
        p.2.2 ∈ (D.vary f (L p.2.1)).shifted (observed (H p.1) p.2.1) 1 ∧
        Q (p.2.1,vertices K D.w p.2.2.1) = 0 := by
  let X := Time × FrameBase D.τ
  let π : X × ℝ → StageFrame × ℝ := fun p => ((p.1.1,vertices K D.w p.1.2),p.2)
  have cp : Continuous π := (continuous_fst.fst.prodMk
    ((vertices_continuous K D.w).comp continuous_fst.snd)).prodMk continuous_snd
  have small : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, ∀ x ∈ (univ : Set X) ×ˢ Icc (0:ℝ) (lastStation K),
      ‖H e i (π x)‖ ≤ D.η := by
    rw [eventually_all]
    intro i
    apply (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro x hx
    have c := (ch i).comp (continuous_fst.prodMk (cp.comp continuous_snd))
    exact ((c.norm.tendsto (0,x)).eventually_lt_const (size i _ _ hx.2)).mono fun _ h => h.le
  let P := {p : ℝ × Time × TestPoint D.τ |
    p.2.2 ∈ (D.vary f (L p.2.1)).shifted (observed (H p.1) p.2.1) 1 ∧
    Q (p.2.1,vertices K D.w p.2.2.1) = 0}
  have closed : IsClosed P := (D.adjusted_closed f cl H ch).inter
    (isClosed_eq (cq.comp (continuous_snd.fst.prodMk
      ((vertices_continuous K D.w).comp continuous_snd.snd.fst))) continuous_const)
  suffices ∃ y ∈ D.adjustedWindow, ∃ᶠ p in 𝓝 ((0:ℝ),y), 0 < p.1 ∧ p ∈ P by
    obtain ⟨⟨u,z⟩,_,hit⟩ := this
    exact ⟨u,z,(hit.mono fun _ h => h.2).mem_of_closed closed,hit⟩
  by_contra! bad
  have off : ∀ᶠ a in 𝓝 (0:ℝ), ∀ y ∈ D.adjustedWindow, ¬ (0 < a ∧ (a,y) ∈ P) := by
    apply D.compact_adjustedWindow.eventually_forall_of_forall_eventually
    intro y hy
    exact (bad y hy).mono fun _ h k => h k.1 k.2
  obtain ⟨a,ha,ok,out⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (small.and off)).exists
  obtain ⟨u,z,hz,q⟩ := resp (H a) (fun i => (ch i).comp (continuous_const.prodMk continuous_id))
    (fun i t x r hr => ok i ((t,x),r) ⟨mem_univ _,hr⟩) Q cq neg pos
  exact out (u,z) ⟨mem_univ _,(D.vary f (L u)).hit_window hz⟩ ⟨ha,hz,q⟩

end
end Tame.Ray.Box.ConeTest

end
