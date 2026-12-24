module

public import Intrexagon.Made
public import Intrexagon.Diamond

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Function Filter Topology Bornology Metric
noncomputable section

theorem round_box :
    ∃ H : Strip ≃ₜ Space, ∀ p, (‖H p‖ < 1 ↔ ‖p‖ < 1) ∧
      (‖H p‖ ≤ 1 ↔ ‖p‖ ≤ 1) := by
  let A := toR3L.symm
  let S := A '' ball (0:Strip) 1
  let B := ball (0:Space) 1
  have cs : Convex ℝ S :=
    (convex_ball _ _).linear_image A.toLinearEquiv.toLinearMap
  have os : IsOpen S := A.toHomeomorph.isOpenMap _ isOpen_ball
  have ns : S ∈ 𝓝 0 := os.mem_nhds ⟨0,mem_ball_self zero_lt_one,map_zero _⟩
  have bs : IsVonNBounded ℝ S :=
    NormedSpace.isVonNBounded_of_isBounded _ (((isCompact_closedBall (0:Strip) 1).image
      A.continuous).isBounded.subset (image_mono ball_subset_closedBall))
  have cb : Convex ℝ B := convex_ball _ _
  have nb : B ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have bb : IsVonNBounded ℝ B := NormedSpace.isVonNBounded_of_isBounded _ isBounded_ball
  let g := gaugeRescaleHomeomorph S B cs ns bs cb nb bb
  let H := A.toHomeomorph.trans g
  have im : H '' ball (0:Strip) 1 = B := by
    have e : g '' S = B := by
      simpa only [os.interior_eq,show interior B = B from isOpen_ball.interior_eq] using
        image_gaugeRescaleHomeomorph_interior cs ns bs cb nb bb
    exact (image_image g A _).symm.trans e
  have cl : H '' closedBall (0:Strip) 1 = closedBall (0:Space) 1 := by
    rw [← closure_ball _ one_ne_zero,H.image_closure,im,closure_ball _ one_ne_zero]
  refine ⟨H,fun p => ⟨?_,?_⟩⟩
  · simpa only [im,B,mem_ball,dist_zero_right] using
      (H.injective.mem_set_image (s := ball (0:Strip) 1) (a := p))
  · simpa only [cl,mem_closedBall,dist_zero_right] using
      (H.injective.mem_set_image (s := closedBall (0:Strip) 1) (a := p))

variable {r s : Z → ℝ}

def normalize (c h : Z → ℝ) (cc : Continuous c) (ch : Continuous h)
    (hp : ∀ u, 0 < h u) : Strip ≃ₜ Strip where
  toFun p := ((p.1 - c p.2) / h p.2,p.2)
  invFun q := (q.1 * h q.2 + c q.2,q.2)
  left_inv p := by
    simp [div_mul_cancel₀ _ (hp _).ne']
  right_inv q := by
    simp [mul_div_cancel_right₀ _ (hp _).ne']
  continuous_toFun := ((continuous_fst.sub (cc.comp continuous_snd)).div
    (ch.comp continuous_snd) (fun p => (hp p.2).ne')).prodMk continuous_snd
  continuous_invFun := ((continuous_fst.mul (ch.comp continuous_snd)).add
    (cc.comp continuous_snd)).prodMk continuous_snd

def disk := closedBall (0:Z) 1

theorem disk_compact : IsCompact disk := isCompact_closedBall _ _
theorem center : (0:Z) ∈ disk := mem_closedBall_self zero_le_one

theorem disk_mem {u : Z} : u ∈ disk ↔ ‖u‖ ≤ 1 := by
  simp [disk,mem_closedBall]

theorem box_open {p : Strip} : ‖p‖ < 1 ↔ |p.1| < 1 ∧ ‖p.2‖ < 1 := by
  change max ‖p.1‖ ‖p.2‖ < 1 ↔ _
  rw [max_lt_iff,Real.norm_eq_abs]

theorem box_closed {p : Strip} : ‖p‖ ≤ 1 ↔ |p.1| ≤ 1 ∧ p.2 ∈ disk := by
  rw [norm_prod_le_iff,Real.norm_eq_abs,disk_mem]

theorem cube_between (cr : Continuous r) (cs : Continuous s)
    (ord : ∀ u ∈ disk, r u < s u) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ ∀ p,
      (‖H p‖ < 1 ↔ ‖p.2‖ < 1 ∧ r p.2 < p.1 ∧ p.1 < s p.2) ∧
      (‖H p‖ ≤ 1 ↔ p.2 ∈ disk ∧ r p.2 ≤ p.1 ∧ p.1 ≤ s p.2) := by
  let a := fun u => (s u - r u)/2
  have ac : Continuous a := (cs.sub cr).div_const _
  obtain ⟨x,dx,min⟩ := disk_compact.exists_isMinOn ⟨0,center⟩ ac.continuousOn
  let c := fun u => (s u + r u)/2
  let h := fun u => max (a x) (a u)
  have hp (u) : 0 < h u := (half_pos (sub_pos.mpr (ord x dx))).trans_le (le_max_left _ _)
  have val (u) (du : u ∈ disk) : h u = a u := max_eq_right (min du)
  let G := normalize c h ((cs.add cr).div_const _) (continuous_const.max ac) hp
  have rising : PL.Rising G := by
    refine ⟨fun _ => rfl,?_⟩
    intro x y e l
    change (x.1-c x.2) / h x.2 < (y.1-c y.2) / h y.2
    rw [e]
    exact div_lt_div_of_pos_right (sub_lt_sub_right l _) (hp _)
  refine ⟨G,rising.made,fun p => ?_⟩
  let y := p.2
  rw [box_open,box_closed]
  change (|(p.1 - c y) / h y| < 1 ∧ ‖y‖ < 1 ↔ _) ∧
    (|(p.1 - c y) / h y| ≤ 1 ∧ y ∈ disk ↔ _)
  rw [abs_div,abs_of_pos (hp y),div_lt_iff₀ (hp y),div_le_iff₀ (hp y),one_mul,
    abs_lt,abs_le]
  by_cases dy : y ∈ disk
  · rw [val y dy]
    unfold c a y
    constructor <;> constructor <;> rintro ⟨hx,hy⟩
    · exact ⟨hy,by linarith [hx.1],by linarith [hx.2]⟩
    · exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,hx⟩
    · exact ⟨hy,by linarith [hx.1],by linarith [hx.2]⟩
    · exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,hx⟩
  · have large : ¬ ‖y‖ < 1 := fun e => dy (disk_mem.mpr e.le)
    simp only [← show y = p.2 from rfl,dy,large,and_false,false_and,iff_self,and_self]

end
end Tame.Stack

end
