module

public import Intrexagon.Projective

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Triangle
noncomputable section
variable {v : Fin 6 → Space}

private theorem Test.frame_span (u : Test (ordinary v)) :
    Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤ := by
  let M := Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0}
  have b : v 1-v 0 ∈ M := Submodule.subset_span (by simp)
  have c : v 3-v 0 ∈ M := Submodule.subset_span (by simp)
  have d : v 4-v 0 ∈ M := Submodule.subset_span (by simp)
  apply top_unique
  intro X _
  let R := ordinary v
  have ne : base ![R 0,R 0,R 0,R 1,R 3,R 4] ≠ 0 := right_ne_zero_of_mul u.L.ne'
  obtain ⟨a,i,j,k,rep⟩ := coords ne (affineRow (X+v 0))
  have img := congrArg (recenter (v 0)) rep
  simp only [map_add,map_smul] at img
  simp [R,ordinary,recenter_row] at img
  rw [img.2]
  exact M.add_mem (M.add_mem (M.smul_mem _ b) (M.smul_mem _ c)) (M.smul_mem _ d)

theorem Test.trefoil (u : Test (ordinary v)) : TrefoilHexagon v := by
  obtain ⟨x,z,w,a,e,f,h,l,rel,px,pz,pw,pa,pe,pf,ph,pl,xz,zw,wa⟩ := u.relations
  have read {i : Fin 6} {x z w a : ℝ}
      (e : ordinary v i = (-x) • ordinary v 1 + z • ordinary v 4 + w • ordinary v 3 - a • ordinary v 0) :
      Normal (x,z,w,a) ∧ v i = point (v 0) (v 1) (v 3) (v 4) (x,z,w,a) := by
    have r := congrArg decode e
    simp only [ordinary,Function.comp_apply,map_add,map_sub,map_smul,decode_row,Prod.smul_mk,
      Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul,mul_one,Prod.mk.injEq] at r
    exact ⟨r.1.symm,r.2⟩
  obtain ⟨hv,red⟩ := read rel.1
  obtain ⟨hd,blue⟩ := read rel.2
  have ord : Model.Ordered (cols (x,z,w,a) (e,f,h,l)) :=
    direct_order ⟨⟨⟨pz,pw,pa⟩,⟨pf,ph,pl⟩,sub_pos.mp zw,sub_pos.mp wa⟩,
      px,(mul_comm e z).trans_lt (sub_pos.mp xz)⟩ pe
  obtain ⟨E,eq,vp,dp,o⟩ := coefficient_frame (P := v) u.frame_span hv hd ord red blue
  rw [← eq]
  exact (Lift.Chamber.ordered_hex vp dp o).affine E

end
end Tame.Minor

end
