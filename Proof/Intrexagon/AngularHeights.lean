module

public import Intrexagon.AngularTriple

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x z u v w r s R : ℝ} {D V : Set ℝ}
  {C H : Set Pt}
open Graph Level

theorem Viewing.three_on (v : Viewing J K t D C) (u : Unconfined K D) (X : Set ℝ) :
    ∀ᶠ r : D in residual D, ThreeOn J K r X := by
  apply three_on_of X continuous_subtype_val v.faithful v.escapes (u.constrained v.faithful)
  filter_upwards [typical J continuous_subtype_val v.escapes] with r typ
  intro H i w
  exact v.variable (X := X) u r.property (u.sparse v.faithful typ)

theorem Viewing.three (v : Viewing J K t D C) (u : Unconfined K D) :
    ∀ᶠ r : D in residual D, ThreeHeights J K r :=
  eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
    v.three_on u _

theorem World.clean (v : World J K t D C) :
    ∀ᶠ r : D in residual D, CleanPlane J K r := by
  rcases v.aligned.2 with h|u
  · exact clean_plane v.faithful continuous_subtype_val v.escapes
      (fun i j => h i i.property j j.property)
  filter_upwards [typical J continuous_subtype_val v.escapes,v.three u,separate_corners continuous_subtype_val (u.constrained v.faithful)]
    with r a b c
  exact ⟨u.sparse v.faithful a,b,c,fun _ _ _ _ _ z => (u.miss a _ z rfl).elim⟩

end
end Tame.Angle

end
