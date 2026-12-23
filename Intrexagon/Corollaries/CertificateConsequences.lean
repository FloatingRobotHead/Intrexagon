module

public import Intrexagon.Corollaries.CertificateGeometry

@[expose] public section
namespace Tame.Minor
open Set Triangle Model Hull
noncomputable section
variable {v : Fin 6 → Space}

theorem Test.corollary_frame_span (u : Test (ordinary v)) :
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


theorem Test.corollary_parameters (t : Test (ordinary v)) :
    ∃ u z w a e f h l : ℝ,
      Normal (u,z,w,a) ∧ Normal (e,f,h,l) ∧
      v 2 = point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) ∧
      v 5 = point (v 0) (v 1) (v 3) (v 4) (e,f,h,l) ∧
      Weights u z w a e f h l ∧ 0 < l*u-a*e := by
  obtain ⟨u,z,w,a,e,f,h,l,rel,wt⟩ := t.relations
  have read {i : Fin 6} {x z w a : ℝ}
      (e : ordinary v i = (-x) • ordinary v 1 + z • ordinary v 4 + w • ordinary v 3 - a • ordinary v 0) :
      Normal (x,z,w,a) ∧ v i = point (v 0) (v 1) (v 3) (v 4) (x,z,w,a) := by
    have r := congrArg decode e
    simp only [ordinary,Function.comp_apply,map_add,map_sub,map_smul,decode_row,Prod.smul_mk,
      Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul,mul_one,Prod.mk.injEq] at r
    exact ⟨r.1.symm,r.2⟩
  obtain ⟨nv,ev⟩ := read rel.1
  obtain ⟨nd,ed⟩ := read rel.2
  have eq := rel.values.2.2.2.2.1
  have pos := t.s
  rw [eq,mul_left_comm] at pos
  have hu : 0 < u*l-a*e := pos_of_mul_pos_left pos t.L.le
  exact ⟨u,z,w,a,e,f,h,l,nv,nd,ev,ed,wt,by nlinarith [hu]⟩

theorem Test.hull_witness (t : Test (ordinary v)) : ∃ P Q, Hull.Witness v P Q := by
  obtain ⟨u,z,w,a,e,f,h,l,nv,nd,ev,ed,wt,hu⟩ := t.corollary_parameters
  obtain ⟨pu,pz,pw,pa,pe,pf,ph,pl,uf,zh,wl⟩ := wt
  exact Hull.geometric_witness t.corollary_frame_span nv nd ev.symm ed.symm
    pa pl pe pw pz hu (by nlinarith [zh]) (by nlinarith [wl])

theorem Certified.hull_witness (c : Certified v) : ∃ P Q, Hull.Witness v P Q := by
  rcases c with t|t
  · exact t.hull_witness
  obtain ⟨P,Q,ne,h⟩ := t.hull_witness
  refine ⟨P,Q,ne,?_⟩
  intro H s nz meet
  exact Hull.unlabel (h := fun i => H (v i)-s) (f := fun i => i+1) (Or.inl (fun i => by simp)) (h H s nz meet)

private theorem nonflat_form (t : Test (ordinary v)) (H : Space →ₗ[ℝ] ℝ)
    (nz : H ≠ 0) (s : ℝ) :
    ¬ (H (v 0)=s ∧ H (v 1)=s ∧ H (v 3)=s ∧ H (v 4)=s) := by
  rintro ⟨a,b,c,d⟩
  have sub : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} ≤ LinearMap.ker H := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> simp [LinearMap.mem_ker,map_sub,a,b,c,d]
  rw [t.corollary_frame_span] at sub
  exact nz (LinearMap.ext fun x => sub (Submodule.mem_top (x := x)))

def Alternating3 (x y z : ℝ) : Prop :=
    (0 < x ∧ y < 0 ∧ 0 < z) ∨ (x < 0 ∧ 0 < y ∧ z < 0)

theorem Test.plane_first (t : Test (ordinary v)) (H : Space →ₗ[ℝ] ℝ)
    (nz : H ≠ 0) (s : ℝ) (h0 : H (v 0)=s) (h1 : H (v 1)=s) (h2 : H (v 2)=s) :
    Alternating3 (H (v 3)-s) (H (v 4)-s) (H (v 5)-s) := by
  obtain ⟨u,z,w,a,e,f,h,l,nv,nd,ev,ed,wt,hu⟩ := t.corollary_parameters
  obtain ⟨pu,pz,pw,pa,pe,pf,ph,pl,uf,zh,wl⟩ := wt
  have red := value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nv
  have blue := value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nd
  rw [← ev,h0,h1,h2] at red
  rw [← ed,h0,h1] at blue
  have nz3 : H (v 3)-s ≠ 0 := by
    intro eq
    have zero : z*(H (v 4)-s)=0 := by nlinarith [red]
    have e4 : H (v 4)=s := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pz.ne')
    exact nonflat_form t H nz s ⟨h0,h1,sub_eq_zero.mp eq,e4⟩
  have rel : z*(H (v 5)-s) = (z*h-w*f)*(H (v 3)-s) := by
    linear_combination z*blue - f*red
  rcases lt_or_gt_of_ne nz3 with neg|pos
  · right
    exact ⟨neg,pos_of_mul_pos_right (by nlinarith [red,mul_neg_of_pos_of_neg pw neg]) pz.le,
      neg_of_mul_neg_right (by nlinarith [rel,mul_neg_of_pos_of_neg zh neg]) pz.le⟩
  · left
    exact ⟨pos,neg_of_mul_neg_right (by nlinarith [red,mul_pos pw pos]) pz.le,
      pos_of_mul_pos_right (by nlinarith [rel,mul_pos zh pos]) pz.le⟩

theorem Test.plane_last (t : Test (ordinary v)) (H : Space →ₗ[ℝ] ℝ)
    (nz : H ≠ 0) (s : ℝ) (h5 : H (v 5)=s) (h0 : H (v 0)=s) (h1 : H (v 1)=s) :
    Alternating3 (H (v 2)-s) (H (v 3)-s) (H (v 4)-s) := by
  obtain ⟨u,z,w,a,e,f,h,l,nv,nd,ev,ed,wt,hu⟩ := t.corollary_parameters
  obtain ⟨pu,pz,pw,pa,pe,pf,ph,pl,uf,zh,wl⟩ := wt
  have red := value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nv
  have blue := value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nd
  rw [← ev,h0,h1] at red
  rw [← ed,h0,h1,h5] at blue
  have nz3 : H (v 3)-s ≠ 0 := by
    intro eq
    have zero : f*(H (v 4)-s)=0 := by nlinarith [blue]
    have e4 : H (v 4)=s := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pf.ne')
    exact nonflat_form t H nz s ⟨h0,h1,sub_eq_zero.mp eq,e4⟩
  have rel : f*(H (v 2)-s) = -(z*h-w*f)*(H (v 3)-s) := by
    linear_combination f*red - z*blue
  rcases lt_or_gt_of_ne nz3 with neg|pos
  · left
    exact ⟨pos_of_mul_pos_right (by nlinarith [rel,mul_neg_of_pos_of_neg zh neg]) pf.le,neg,
      pos_of_mul_pos_right (by nlinarith [blue,mul_neg_of_pos_of_neg ph neg]) pf.le⟩
  · right
    exact ⟨neg_of_mul_neg_right (by nlinarith [rel,mul_pos zh pos]) pf.le,pos,
      neg_of_mul_neg_right (by nlinarith [blue,mul_pos ph pos]) pf.le⟩

theorem Certified.plane_first (c : Certified v) (H : Space →ₗ[ℝ] ℝ)
    (nz : H ≠ 0) (s : ℝ) (h0 : H (v 0)=s) (h1 : H (v 1)=s) (h2 : H (v 2)=s) :
    Alternating3 (H (v 3)-s) (H (v 4)-s) (H (v 5)-s) := by
  rcases c with t|t
  · exact t.plane_first H nz s h0 h1 h2
  exact t.plane_last H nz s h0 h1 h2

end
end Tame.Minor
end
