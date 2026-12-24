module

public import Intrexagon.Independent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn Graph
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode} {C : Set ℝ}

theorem Setting.dust (s : Setting J K t C m) :
    ∀ᶠ q : C in residual C, Dust J K q m ∧ Dust J K.back (-q.val) m := by
  cases m with
  | straight => exact Eventually.of_forall fun _ => by simp [Dust]
  | plane =>
    have esc : EscapesLines (fun q : C => K.curve q) := escapes_viewers s.2
    have flat (q r : C) : J.Y (K.curve q - K.curve r) = 0 := by
      change signal J K r q = 0
      rw [s.1.plane r.property]
      exact (s.1.level q q.property).self_of_nhds
    have eq : K.back.curve ∘ (fun q : C => -q.val) = fun q : C => K.curve q := by
      funext q
      change K.curve (- -q.val) = _
      rw [neg_neg]
    have e : EscapesLines (K.back.curve ∘ (fun q : C => -q.val)) := by rwa [eq]
    have ff (q r : C) : J.Y (K.back.curve (-q.val) - K.back.curve (-r.val)) = 0 := by
      change J.Y (K.curve (- -q.val) - K.curve (- -r.val)) = 0
      rw [neg_neg,neg_neg]
      exact flat q r
    filter_upwards [clean_plane (K := K) (ξ := (Subtype.val : C → ℝ)) s.1.faithful
      continuous_subtype_val esc flat,clean_plane s.1.faithful continuous_subtype_val.neg e ff]
      with q h k
    exact ⟨fun _ => h,fun _ => k⟩

end
end Tame.Level

end
