module

public import JDistinct
public import CommonLoop
public import FullArcFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem opposing_of_failure (same : A.I = A.J) (no : ¬ Minor.HasCertificate K) :
    ∃ F : PlaneEquation A.P, ArmEnd K F.H F.d A.I false ∧ ArmEnd K (-F.H) (-F.d) A.I true := by
  obtain ⟨F⟩ := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  have hp := listed_closed A.pin.listed
  obtain ⟨E,start⟩ : ∃ E : PlaneEquation A.P, ArmEnd K E.H E.d A.I false :=
    (arm_end_choice hp F A.pin.left false).elim (fun h => ⟨F,h⟩) (fun h => ⟨F.flip,h⟩)
  by_cases last : ArmEnd K (-E.H) (-E.d) A.I true
  · exact ⟨E,start,last⟩
  have stop := (arm_end_choice hp E A.pin.left true).resolve_right last
  by_cases first : ArmEnd K (-E.H) (-E.d) A.I false
  · exact ⟨E.flip,first,by simpa [PlaneEquation.flip] using stop⟩
  have both : ∀ r, ArmEnd K E.H E.d A.I r := Bool.forall_bool.mpr ⟨start,stop⟩
  have h : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r := Bool.forall_bool.mpr ⟨first,last⟩
  obtain ⟨a,b,full⟩ := canonical A E both
  obtain ⟨_,_,_,_,_,_,track⟩ := track_of_marks same no full both h
  exact (no (track.trefoil same full)).elim

end Tame.Ray.Box.Common

end
