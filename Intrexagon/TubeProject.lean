module

public import Intrexagon.TubeBanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {y : R3} {u z : Plane} {t : T} {a b r : ℝ}
variable {p q : Domain}

def azimuth (z : Plane) := invFun rim (‖z‖⁻¹ • z)

theorem azimuth_eq (m : 0 < ‖z‖) : rim (azimuth z) = ‖z‖⁻¹ • z :=
  invFun_eq ⟨angle z m,rim_angle z m⟩

theorem azimuth_unit (t) : azimuth (rim t) = t := by
  apply rim_inj
  rw [azimuth_eq (by simp),rim_norm,inv_one,one_smul]

theorem azimuth_step (t) (h : 0 < r) : azimuth (r • rim t) = t := by
  apply rim_inj
  have n : ‖r • rim t‖ = r := by rw [norm_smul_of_nonneg h.le,rim_norm,mul_one]
  rw [azimuth_eq (n.symm ▸ h),n,inv_smul_smul₀ h.ne']

theorem azimuth_cont : ContinuousOn azimuth {z : Plane | 0 < ‖z‖} := by
  apply (rim_cont.isClosedEmbedding rim_inj).toIsInducing.continuousOn_iff.mpr
  have h : ContinuousOn id {z : Plane | 0 < ‖z‖} := continuousOn_id
  exact ((h.norm.inv₀ fun z m => (show 0 < ‖z‖ from m).ne').smul h).congr (fun _ m => azimuth_eq m)

theorem azimuth_back (h : 0 < ‖z‖) : ‖z‖ • rim (azimuth z) = z := by
  rw [azimuth_eq h,smul_inv_smul₀ h.ne']

def coords (p : Domain) := (p.1,azimuth p.2)
abbrev jacket := {p : Domain | 1 ≤ ‖p.2‖}

theorem coords_cont : ContinuousOn coords jacket :=
  continuous_fst.continuousOn.prodMk
    (azimuth_cont.comp continuous_snd.continuousOn fun p m => show 0 < ‖p.2‖ from zero_lt_one.trans_le m)

theorem coords_unique (a : p ∈ jacket) (b : q ∈ jacket)
    (e : coords p = coords q) (n : ‖p.2‖ = ‖q.2‖) : p = q := by
  have t : azimuth p.2 = azimuth q.2 := congrArg Prod.snd e
  refine Prod.ext (congrArg (Prod.fst : T × T → T) e) ?_
  exact (azimuth_back (zero_lt_one.trans_le a)).symm.trans
    ((congrArg₂ (fun (d:ℝ) y => d • rim y) n t).trans (azimuth_back (zero_lt_one.trans_le b)))

def offset (p : Domain) := min (‖p.2‖ - 1) 1

theorem offset_mem (m : p ∈ jacket) : offset p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (sub_nonneg.mpr m) zero_le_one,min_le_right _ _⟩
theorem offset_eq (m : p ∈ DoubleTube) : offset p = ‖p.2‖ - 1 :=
  min_eq_left (by linarith [show ‖p.2‖ ≤ 2 from m])
theorem offset_lt (m : p ∈ jacket) (n : p ∈ OpenDouble) : offset p ∈ Ico (0:ℝ) 1 :=
  ⟨(offset_mem m).1,(min_le_left _ _).trans_lt (by linarith [show ‖p.2‖ < 2 from n])⟩

theorem realize (u : T × T) (i : a ∈ Ico (0:ℝ) 1) :
    ∃ p ∈ jacket, p ∈ OpenDouble ∧ coords p = u ∧ offset p = a := by
  have h : 0 < a+1 := by linarith [i.1]
  let p : Domain := (u.1,(a+1) • rim u.2)
  have e : ‖p.2‖ = a+1 := by dsimp [p]; rw [norm_smul_of_nonneg h.le,rim_norm,mul_one]
  exact ⟨p,show 1 ≤ ‖p.2‖ by rw [e]; linarith [i.1],
    show ‖p.2‖ < 2 by rw [e]; linarith [i.2],
    Prod.ext rfl (azimuth_step _ h),by rw [offset,e,add_sub_cancel_right,min_eq_left i.2.le]⟩

end
end Tame.Subdivision

end
