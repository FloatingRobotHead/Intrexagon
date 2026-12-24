module

public import ShapeAdjusted

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ) {L : Time → PairLevel}

set_option maxHeartbeats 1200000 in
theorem adjusted_closed (cl : Continuous L) (H : ℝ → FrameField)
    (ch : ∀ i, Continuous (fun x : ℝ × StageFrame × ℝ => H x.1 i x.2)) :
    IsClosed {y : ℝ × Time × TestPoint D.τ |
      y.2.2 ∈ (D.vary f (L y.2.1)).shifted (observed (H y.1) y.2.1) 1} := by
  let Y := ℝ × Time × TestPoint D.τ
  apply contact_closed K D.ht D.hw D.hs D.ρ D.σ D.C D.cc
    (z := fun y : Y => y.2.2) continuous_snd.snd
    (L := fun y : Y => L y.2.1) (cl.comp continuous_snd.fst)
    (R := fun y : Y => (D.vary f (L y.2.1)).moved (observed (H y.1) y.2.1) 1)
  intro i r hr
  have cp : Continuous (fun y : Y => (y.2.1,vertices K D.w y.2.2.1)) :=
    continuous_snd.fst.prodMk ((vertices_continuous K D.w).comp continuous_snd.snd.fst)
  exact ((D.vary_cont f cl i).comp
    ((continuous_snd.fst.prodMk continuous_snd.snd.fst).prodMk hr)).sub
    ((continuous_const (y := (1:ℝ))).smul ((ch i).comp (continuous_fst.prodMk (cp.prodMk hr))))

def adjustedWindow : Set (Time × TestPoint D.τ) := univ ×ˢ testWindow K D.τ

theorem compact_adjustedWindow : IsCompact D.adjustedWindow :=
  isCompact_univ.prod (compact_testWindow K D.τ)

theorem sweep_compact (cl : Continuous L) : IsCompact (D.sweep f L) := by
  let A := {y : Time × TestPoint D.τ | y.2 ∈ (D.vary f (L y.1)).S}
  have closed : IsClosed A := by
    have h := (D.adjusted_closed f cl (fun _ => 0) (fun _ => continuous_const)).preimage
      (show Continuous (fun y : Time × TestPoint D.τ => ((0:ℝ), y)) from
        continuous_const.prodMk continuous_id)
    simpa only [A,preimage_ofPred_eq,shifted,moved,observed,Pi.zero_apply,smul_zero,sub_zero,S,RawTest,
      contactSet] using h
  have ca : IsCompact A := by
    apply D.compact_adjustedWindow.of_isClosed_subset closed
    intro y hy
    exact ⟨mem_univ _,mem_univ _,mem_univ _,mem_univ _,hy.2.2.2.1,hy.2.2.2.2.1⟩
  have cp : Continuous (projectTest K (τ := D.τ) D.w) :=
    continuous_fst.prodMk ((vertices_continuous K D.w).comp continuous_snd.fst)
  have eq : D.sweep f L = projectTest K D.w '' A := by
    ext ⟨u,v⟩
    constructor
    · change v ∈ (D.vary f (L u)).B → _
      rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨(u,z),hz,rfl⟩
    · rintro ⟨⟨t,z⟩,hz,h⟩
      change (t,vertices K D.w z.1) = (u,v) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨z.1,⟨z,hz,rfl⟩,rfl⟩
  rw [eq]
  exact ca.image cp

end
end Tame.Ray.Box.ConeTest

end
