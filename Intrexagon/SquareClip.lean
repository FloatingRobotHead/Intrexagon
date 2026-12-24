module

public import Intrexagon.SquareAct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F G : Plane ≃ₜ Plane} {f g : Plane → ℝ}

theorem clip (h : 0 ≤ k) (t : k < 1) (u : 0 ≤ l)
    (m : 0 < a) (b c : ℝ) :
    ∃ F : Plane ≃ₜ Plane, Act F ∧ ∀ z,
      |a*z.1+b*z.2+c-z.1| ≤ room k l z → F z = (a*z.1+b*z.2+c,z.2) := by
  let g := fun z : Plane => a*z.1+b*z.2+c-z.1
  let f := fun z : Plane => Flow.clipped (room k l z) (g z)
  have bd (z) : room k l z ∈ Icc 0 k := ⟨room_nn _ _ _,max_le h ((min_le_left _ _).trans
    (mul_le_of_le_one_right h (sub_le_self _ (abs_nonneg _))))⟩
  have cF : Continuous (fun z : Plane => a*z.1+b*z.2+c) := by fun_prop
  obtain ⟨F,_,w⟩ := Flow.clipped_product (room_cont _ _) bd
    (fun _ _ e r => room_lip h t e r) cF (fun x y e r => by
      rw [e]
      exact add_lt_add_left (add_lt_add_left (mul_lt_mul_of_pos_left r m) _) _)
  have ip := Writes.ident (univ : Set Plane) id
  have pg : Form univ g := ((((ip.fst.mul a).add (ip.snd.mul b)).add
    (Writes.const _ _ c)).sub ip.fst)
  have r := room_form k l
  have pf : Form univ f := r.neg.mx (r.mn pg)
  refine ⟨F,⟨((ip.fst.add pf).prod ip.snd).congr (fun _ _ => (w _).symm),?_⟩,?_⟩
  · intro z n
    rw [w,room_out h u n,Flow.clip_at_zero,add_zero,Prod.mk.eta,id_eq]
  intro z k0
  rw [w,Flow.clip_of_small k0]
  exact Prod.ext (add_sub_cancel _ _) rfl

theorem squeeze {r : ℝ} (p : 0 < r) (l : r ≤ 1) :
    ∃ F : Plane ≃ₜ Plane, Act F ∧ ∀ z : Plane, ‖z‖ ≤ 1/2 → F z = r • z := by
  obtain ⟨G,h,t⟩ := clip (sub_nonneg.mpr l) (sub_lt_self _ p) (sub_nonneg.mpr l) p 0 0
  have u (z : Plane) (m : ‖z‖ ≤ 1/2) : G z = (r*z.1,z.2) := by
    have e := (norm_fst_le z).trans m
    have v := (norm_snd_le z).trans m
    rw [Real.norm_eq_abs] at e v
    have a : r*z.1+0*z.2+0-z.1 = -(1-r)*z.1 := by
      rw [zero_mul,add_zero,add_zero,neg_sub,sub_mul,one_mul]
    have cap {t : ℝ} (w : |t| ≤ 1/2) : (1-r)*|z.1| ≤ (1-r)*(1-|t|) :=
      mul_le_mul_of_nonneg_left (e.trans (by
        simpa only [sub_half] using (sub_le_sub_left w 1))) (sub_nonneg.mpr l)
    have k : |r*z.1+0*z.2+0-z.1| ≤ room (1-r) (1-r) z := by
      rw [a,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr l)]
      exact (le_min (cap e) (cap v)).trans (le_max_right 0 _)
    simpa only [zero_mul,add_zero] using t z k
  refine ⟨_,h.other.comp h,fun z m => ?_⟩
  change turn (G (turn (G z))) = r • z
  rw [u z m]
  have a : ‖turn (r*z.1,z.2)‖ ≤ 1/2 := by
    rw [Prod.norm_def] at m
    change max ‖z.2‖ ‖r*z.1‖ ≤ 1/2
    rw [norm_mul,Real.norm_of_nonneg p.le]
    exact max_le (max_le_iff.mp m).2 ((mul_le_of_le_one_left (norm_nonneg _) l).trans (max_le_iff.mp m).1)
  rw [u _ a]
  rfl

end
end Tame.Square

end
