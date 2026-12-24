module

public import Tame.ContinuousChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set
noncomputable section

abbrev Controls := (ℝ × ℝ) × Point × Point
abbrev Angles (τ : ℝ) :=
  (Base τ × Time × Time) × (Time × Time) × LineParam × Time
abbrev Inputs (τ : ℝ) := Angles τ × (ℝ × ℝ) × Controls

namespace Inputs
variable (τ : ℝ)

def z (x : Inputs τ) := x.1.1.1
def a (x : Inputs τ) := x.1.1.2.1
def b (x : Inputs τ) := x.1.1.2.2
def h (x : Inputs τ) := x.1.2.1.1
def j (x : Inputs τ) := x.1.2.1.2
def l (x : Inputs τ) := x.1.2.2.1
def κ (x : Inputs τ) := x.1.2.2.2
def r (x : Inputs τ) := x.2.1.1
def s (x : Inputs τ) := x.2.1.2
def p (x : Inputs τ) := x.2.2.1.1
def μ (x : Inputs τ) := x.2.2.1.2
def e (x : Inputs τ) := x.2.2.2.1
def f (x : Inputs τ) := x.2.2.2.2

theorem cz : Continuous (z τ) := continuous_fst.fst.fst
theorem ca : Continuous (a τ) := continuous_fst.fst.snd.fst
theorem cb : Continuous (b τ) := continuous_fst.fst.snd.snd
theorem ch : Continuous (h τ) := continuous_fst.snd.fst.fst
theorem cj : Continuous (j τ) := continuous_fst.snd.fst.snd
theorem cl : Continuous (l τ) := continuous_fst.snd.snd.fst
theorem cκ : Continuous (κ τ) := continuous_fst.snd.snd.snd
theorem cr : Continuous (r τ) := continuous_snd.fst.fst
theorem cs : Continuous (s τ) := continuous_snd.fst.snd
theorem cp : Continuous (p τ) := continuous_snd.snd.fst.fst
theorem cμ : Continuous (μ τ) := continuous_snd.snd.fst.snd
theorem ce : Continuous (e τ) := continuous_snd.snd.snd.fst
theorem cf : Continuous (f τ) := continuous_snd.snd.snd.snd

variable (K : Knot)

def A (x : Inputs τ) := first K (z τ x)
def U (x : Inputs τ) := travel K (z τ x,h τ x)
def W (x : Inputs τ) := second K (z τ x)
def Z (x : Inputs τ) := K.curve ((z τ x).1.val + (z τ x).2.val + (j τ x).val)
def dir (x : Inputs τ) := direction K (z τ x)

def g (x : Inputs τ) := increase K (l τ x) (z τ x).1 (h τ x)
def t (x : Inputs τ) := increase K (l τ x) ((z τ x).1.val + (z τ x).2.val) (j τ x)

def clearance (x : Inputs τ) := min
    (ahead (A τ K x) (U τ K x) (W τ K x) (dir τ K x) (1-(κ τ x).val))
    (ahead (A τ K x) (U τ K x) (W τ K x) (dir τ K x) (κ τ x))

theorem cA : Continuous (A τ K) := K.continuous.comp (cz τ).fst.subtype_val
theorem cU : Continuous (U τ K) := (travel_continuous K).comp ((cz τ).prodMk (ch τ))
theorem cW : Continuous (W τ K) :=
  K.continuous.comp ((cz τ).fst.subtype_val.add (cz τ).snd.subtype_val)
theorem cZ : Continuous (Z τ K) :=
  K.continuous.comp (((cz τ).fst.subtype_val.add (cz τ).snd.subtype_val).add (cj τ).subtype_val)
theorem cdir (ht : 0 < τ) : Continuous (dir τ K) :=
  ((((cW τ K).sub (cA τ K)).norm.inv₀
    (fun x => norm_ne_zero_iff.mpr (secant_nonzero K ht (z τ x))))).smul ((cW τ K).sub (cA τ K))
theorem cg : Continuous (g τ K) :=
  increase_cont (cl τ) (cz τ).fst.subtype_val (ch τ).subtype_val
theorem ct : Continuous (t τ K) :=
  increase_cont (cl τ) ((cz τ).fst.subtype_val.add (cz τ).snd.subtype_val) (cj τ).subtype_val

theorem cclearance (ht : 0 < τ) : Continuous (clearance τ K) :=
  (ahead_cont (cA τ K) (cU τ K) (cW τ K) (cdir τ K ht)
    (continuous_const.sub (cκ τ).subtype_val)).min
      (ahead_cont (cA τ K) (cU τ K) (cW τ K) (cdir τ K ht) (cκ τ).subtype_val)

def exactSet : Set (Inputs τ) := {x | g τ K x = 0 ∧ t τ K x = 0 ∧
    secant K (z τ x) (r τ x) = travel K (z τ x,a τ x) ∧
    secant K (z τ x) (s τ x) = travel K (z τ x,b τ x)}

theorem exact_closed (ht : 0 < τ) : IsClosed (exactSet τ K) :=
  (isClosed_eq (cg τ K) continuous_const).inter
    ((isClosed_eq (ct τ K) continuous_const).inter
      ((isClosed_eq ((secant_continuous K ht).comp ((cz τ).prodMk (cr τ)))
        ((travel_continuous K).comp ((cz τ).prodMk (ca τ)))).inter
      (isClosed_eq ((secant_continuous K ht).comp ((cz τ).prodMk (cs τ)))
        ((travel_continuous K).comp ((cz τ).prodMk (cb τ))))))

def Valid (x : Inputs τ) := W τ K x ∈ through K (l τ x) ∧
    (x ∈ exactSet τ K → Straight K (z τ x) (a τ x) (b τ x) (r τ x) (s τ x))

theorem uniform_clearance (ht : 0 < τ) {E : Set (Inputs τ)} (com : IsCompact E)
    (valid : ∀ x ∈ E, Valid τ K x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, x ∈ exactSet τ K → 2*δ < clearance τ K x := by
  have positive (x) (hx : x ∈ E ∩ exactSet τ K) : 0 < clearance τ K x := by
    obtain ⟨w,Q⟩ := valid x hx.1
    have pos := forward (Q hx.2) w (h := h τ x) hx.2.1
    exact lt_min (pos (unitInterval.symm (κ τ x))) (pos (κ τ x))
  obtain ⟨d,hd,lower⟩ := (com.inter_right (exact_closed τ K ht)).exists_forall_le'
    (cclearance τ K ht).continuousOn positive
  exact ⟨d/3,by positivity,fun x hx he => lt_of_lt_of_le (by linarith) (lower x ⟨hx,he⟩)⟩

end Inputs
end
end Tame.Ray.Split

end
