module

public import Intrexagon.SubdivisionFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turnover
open Set Function Topology Filter Metric WeakSakuma Poly
open scoped OnePoint
noncomputable section
variable {x : R3} {S : Set R3} {t u h a b k : ℝ}

def alter (k h : ℝ) (x : R3) : R3 :=
  (clip k h x.1,clip k h x.2.1,clip k h x.2.2)

theorem change_norm (p : 0 < k) (n : 0 ≤ h) (x : R3) : ‖alter k h x‖ = clip k h ‖x‖ := by
  simp only [alter,Prod.norm_def,Real.norm_eq_abs,clip_abs p n,(clip_mono p h).map_max]

theorem change_back (p : 0 < k) (n : 0 ≤ h) (x : R3) :
    alter k⁻¹ h (alter k h x) = x := by simp [alter,clip_back p n]

theorem change_cont {U : Type*} [TopologicalSpace U] {s : U → ℝ} {f : U → R3}
    (k : ℝ) (a : Continuous s) (b : Continuous f) :
    Continuous (fun x => alter k (s x) (f x)) := by unfold alter clip; fun_prop

theorem change_form {s : R3 → ℝ} {f : R3 → R3} (k : ℝ) (a : Form S s) (b : Form S f) :
    Form S (fun x => alter k (s x) (f x)) := by
  exact (a.clip k b.fst).prod (a.pairClip k b.snd)

end
end Tame.Turnover

end
