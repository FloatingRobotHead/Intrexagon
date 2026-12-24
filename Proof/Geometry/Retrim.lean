module

public import ClosedTests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
noncomputable section

variable {τ w : ℝ}

def retrim (_hs : w < 1/2) (v : ℝ) (x : FrameBase τ) : FrameBase τ :=
  (x.1, fun i => projIcc 0 1 zero_le_one ((gap v x i - w) / (1-2*w)))

theorem retrim_continuous (hs : w < 1/2) (v : ℝ) :
    Continuous (retrim (τ := τ) hs v) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    continuous_projIcc.comp (((gap_continuous v i).sub continuous_const).div_const _))

theorem retrim_seam (hs : w < 1/2) (v : ℝ) (d : Icc τ (1-τ)) (u : Bool → Time) :
    ∃ u', retrim hs v (topEdge d,u) = (topEdge d,u') ∧
      retrim hs v (bottom d,u) = (bottom d,u') :=
  ⟨(retrim hs v (topEdge d,u)).2,rfl,rfl⟩

theorem retrim_gap (hs : w < 1/2) {v : ℝ} {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) (i : Bool) :
    gap w (retrim hs v x) i = gap v x i := by
  have pos : 0 < 1 - 2*w := by linarith
  have bounds : (gap v x i - w) / (1 - 2*w) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (mem i).1) pos.le,
      (div_le_iff₀ pos).mpr (by linarith [(mem i).2])⟩
  change w + (1 - 2*w) * (projIcc 0 1 zero_le_one ((gap v x i - w) / (1-2*w))).val =
    gap v x i
  rw [projIcc_of_mem _ bounds]
  dsimp
  rw [mul_div_cancel₀ _ pos.ne', add_sub_cancel]

theorem retrim_vertices (K : Knot) (hs : w < 1/2) {v : ℝ} {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) :
    vertices K w (retrim hs v x) = vertices K v x := by
  unfold vertices
  rw [retrim_gap hs mem,retrim_gap hs mem]
  rfl

theorem retrim_growth (K : Knot) (hw : 0 < w) (hs : w < 1/2) {v : ℝ}
    (hv : 0 < v) (hv' : v < 1/2) {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) (i : Bool) :
    growth K hw hs (retrim hs v x) i = growth K hv hv' x i := by
  have same : chord K w (retrim hs v x) = chord K v x := by
    unfold chord
    rw [retrim_gap hs mem]
    rfl
  unfold growth increase
  rw [wz_line,wz_line,same,retrim_gap hs mem]
  rfl

end
end Tame.Ray.Box

end
