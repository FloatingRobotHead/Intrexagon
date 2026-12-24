module

public import LateRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

namespace ScaleArray
variable (no : ¬ Minor.HasCertificate K) (ne : A.I ≠ A.J)
include no ne

theorem final_consistent (E : PlaneEquation A.P) :
    ¬ (ArmEnd K E.H E.d A.J false ∧ ArmEnd K (-E.H) (-E.d) A.J true) := by
  rintro ⟨f,r⟩
  obtain ⟨m,hm⟩ := A.ready.exists
  obtain ⟨k,late⟩ := (hm.opposite no ne 0 E true f).exists
  obtain ⟨z,hz,i,j,ij,si,sj,_⟩ := A.both (cell m 0 k) E 1 one_ne_zero
  exact (late i j z ⟨hz,ij,si,sj⟩).1 r

theorem initial_incompatible (E : PlaneEquation A.P) :
    ¬ (ArmEnd K E.H E.d A.I false ∧ ArmEnd K E.H E.d A.I true) := by
  rintro ⟨f,r⟩
  obtain ⟨m,hm⟩ := A.ready.exists
  obtain ⟨k,late⟩ := (hm.axis no ne 0 E).exists
  obtain ⟨b,i,j,z,sg,sep⟩ := A.axis_request m 0 k E
  apply (late b i j z sg sep).1
  cases b
  · exact r
  · exact f

theorem orient_final :
    ∃ E : PlaneEquation A.P, (∀ r, ArmEnd K E.H E.d A.J r) ∧
      ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.J r := by
  have hp := listed_closed A.pin.listed
  obtain ⟨G⟩ := plane_equation ⟨A.P,A.pin.listed⟩
  let E : PlaneEquation A.P := G
  have choose : ∃ F : PlaneEquation A.P, ArmEnd K F.H F.d A.J false := by
    rcases arm_end_choice hp E A.pin.right false with h|h
    · exact ⟨E,h⟩
    exact ⟨E.flip,h⟩
  obtain ⟨F,hf⟩ := choose
  have nt : ¬ ArmEnd K (-F.H) (-F.d) A.J true :=
    fun h => A.final_consistent no ne F ⟨hf,h⟩
  have ht := (arm_end_choice hp F A.pin.right true).resolve_right nt
  have nf : ¬ ArmEnd K (-F.H) (-F.d) A.J false := by
    intro h
    apply A.final_consistent no ne F.flip
    refine ⟨h,?_⟩
    simpa only [PlaneEquation.flip,neg_neg] using ht
  exact ⟨F,fun r => by cases r <;> assumption,fun r => by cases r <;> assumption⟩

theorem mixed_ends : ∃ (E : PlaneEquation A.P) (rev : Bool), MixedEnds A E rev := by
  obtain ⟨E,yes,only⟩ := A.orient_final no ne
  have hp := listed_closed A.pin.listed
  have upper := arm_end_nonneg hp E A.pin.right (only false) (only true)
  have pos := A.initial_incompatible no ne E
  have right := arm_end_choice hp E A.pin.left true
  rcases arm_end_choice hp E A.pin.left false with f|f
  · have nt := fun t => pos ⟨f,t⟩
    exact ⟨E,false,ne,right.resolve_left nt,nt,f,yes,only,upper⟩
  have t := right.resolve_right fun r => A.initial_incompatible no ne E.flip ⟨f,r⟩
  exact ⟨E,true,ne,f,fun g => pos ⟨g,t⟩,t,yes,only,upper⟩

end ScaleArray
end
end Tame.Ray.Box

end
