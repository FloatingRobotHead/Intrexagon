module
public import Statement

@[expose] public section
namespace WeakSakuma
open Set Radial Tame.Poly
noncomputable section

theorem cone_affine {f F : Plane → Plane} (form : Form (range rim) f)
    (zero : F 0 = 0) (rad : ∀ x, 0 < ‖x‖ → F x = ‖x‖ • f (‖x‖⁻¹ • x)) :
    Form slab F := by
  obtain ⟨A,fin,sel⟩ := form
  let := fin.fintype
  refine Writes.select (fun a : A => fun x => a.val.linear x + ‖x‖ • a.val 0)
    (fun a => (Writes.affine slab id a.val.linear.toAffineMap).add
      ((Writes.ident slab id).norm2.act _)) ?_
  intro x _
  by_cases h : x = 0
  · obtain ⟨a,m,_⟩ := sel _ (mem_range_self (0:T))
    exact ⟨⟨a,m⟩,by simp [h,zero]⟩
  have hx := norm_pos_iff.mpr h
  obtain ⟨a,m,e⟩ := sel _ ⟨angle x hx,rim_angle x hx⟩
  refine ⟨⟨a,m⟩,?_⟩
  change F x = a.linear x + ‖x‖ • a 0
  rw [rad x hx,e,id_eq,congrFun a.decomp,Pi.add_apply,smul_add]
  simp only [map_smul,smul_inv_smul₀ hx.ne']

end
end WeakSakuma
end
