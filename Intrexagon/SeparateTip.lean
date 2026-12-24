module

public import Intrexagon.TailGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

open Engulf

variable {X E : Set Z} {u : Z} {d r ρ : ℝ} {F : Z ≃ₜ Z}

theorem cross_gate (t : SoleTip X u) (k : IsCompact E) (c : IsPreconnected E) (m : u ∈ E)
    (meet : E ∩ X ⊆ {u}) (pos : 0 < d) (out : (E ∩ (ball u d)ᶜ).Nonempty) :
    ∃ r ∈ Ioo 0 d, (X ∩ sphere u r).Nonempty ∧ ∃ (p : Z) (ρ : ℝ), 0 < ρ ∧ closedBall p ρ ⊆ ball u d ∩ Eᶜ ∧
      ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id (E ∪ (ball u d)ᶜ) ∧
        MapsTo F (X ∩ sphere u r) (ball p ρ) := by
  let K := E ∪ (ball u d)ᶜ
  have cl : IsClosed K := k.isClosed.union isOpen_ball.isClosed_compl
  have cc : IsConnected K := IsConnected.union out ⟨⟨u,m⟩,c⟩ (square_exterior _ pos)
  obtain ⟨r,r0,p,hp,n,s⟩ := t.gate meet pos
  have i : Kᶜ ⊆ ball u d := fun _ x => not_not.mp fun z => x (Or.inr z)
  have b : Bornology.IsBounded (pathComponentIn Kᶜ p) :=
    isBounded_ball.subset (pathComponentIn_subset.trans i)
  obtain ⟨ρ,pr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (cl.isOpen_compl.mem_nhds n)
  obtain ⟨F,a,g,f⟩ := compress cl cc n b (t.compact.inter_right isClosed_sphere) s
    (mem_pathComponentIn_self n) isOpen_ball (mem_ball_self pr)
  exact ⟨r,r0,⟨p,hp⟩,p,ρ,pr,fun _ z => ⟨i (inc z),fun e => inc z (Or.inl e)⟩,
    F,a,fun _ x => g (fun y => pathComponentIn_subset y x),f⟩

theorem along_gate (t : SoleTip X u) (k : IsCompact E)
    (meet : E ∩ X ⊆ {u}) (pos : 0 < d) (rd : r ∈ Ioo 0 d) {p : Z} (pr : 0 < ρ)
    (sq : closedBall p ρ ⊆ ball u d ∩ Eᶜ) (fix : EqOn F id (E ∪ (ball u d)ᶜ))
    (g : MapsTo F (X ∩ sphere u r) (ball p ρ)) (non : (X ∩ sphere u r).Nonempty) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ EqOn H id (ball u d)ᶜ ∧ MapsTo H (F '' X) Eᶜ := by
  let B := F '' closedBall u r
  have kb : IsCompact B := (isCompact_closedBall _ _).image F.continuous
  have cb : IsConnected B := ((convex_closedBall _ _).isConnected
    ⟨u,mem_closedBall_self rd.1.le⟩).image F F.continuous.continuousOn
  have sub : B ⊆ ball u d := by
    rintro _ ⟨x,a,rfl⟩
    by_contra n
    have y : F x = x := F.injective (fix (Or.inr n))
    rw [y] at n
    exact n (closedBall_subset_ball rd.2 a)
  obtain ⟨x,hx⟩ := non
  have touch : (B ∩ closedBall p ρ).Nonempty :=
    ⟨F x,⟨x,sphere_subset_closedBall hx.2,rfl⟩,ball_subset_closedBall (g hx)⟩
  apply evacuate isBounded_ball (square_exterior u pos) isOpen_ball kb cb sub pr touch
    k.isClosed.isOpen_compl sq (t.compact.image F.continuous).isClosed
  · change F '' X ∩ frontier (F '' closedBall u r) ⊆ _
    rw [← F.image_frontier]
    rintro _ ⟨⟨i,mi,rfl⟩,⟨j,mj,z⟩⟩
    obtain rfl := F.injective z
    exact g ⟨mi,frontier_closedBall_subset_sphere mj⟩
  rintro _ ⟨⟨i,mi,rfl⟩,n⟩ e
  have z : F i = i := F.injective (fix (Or.inl e))
  have eq : i = u := meet ⟨z ▸ e,mi⟩
  exact n ⟨u,mem_closedBall_self rd.1.le,by rw [eq]⟩

theorem separate : PlanarSeparation := by
  intro u E X k c m more t meet δ pos
  obtain ⟨d,h,out⟩ := small_square more pos
  obtain ⟨r,rd,non,p,ρ,pr,sq,F,a,f,g⟩ := cross_gate t k c m meet h.1 out
  obtain ⟨H,b,w,e⟩ := along_gate t k meet h.1 rd pr sq f g non
  refine ⟨(F.trans H).symm,(a.trans b).symm,?_,?_⟩
  · intro v y
    have n : v ∈ (ball u d)ᶜ := fun z => (mem_ball.mp z).not_ge (h.2.le.trans y)
    exact (F.trans H).symm_apply_eq.mpr ((congrArg H (f (Or.inr n))).trans (w n)).symm
  intro v mv hit
  have q := e (mem_image_of_mem F hit)
  exact q (show (F.trans H) ((F.trans H).symm v) ∈ E from
    by rw [Homeomorph.apply_symm_apply]; exact mv)

theorem repaired : TipRepair := repair_of_planar separate

end
end Tame.Tip

end
