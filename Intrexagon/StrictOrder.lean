module

public import Intrexagon.Strict
public import Intrexagon.Signs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {R : Rows} {v : Fin 6 → Space} {K : Knot}

private theorem turn (a b c d : Fin 6) : m R b c d a = -m R a b c d := by
  have e : frame R b c d a = (frame R a b c d).submatrix (finRotate 4) id := by
    apply Matrix.ext
    intro i
    apply congrFun
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [m,e,Matrix.det_permute,sign_finRotate]
  norm_num [m]

private theorem mirror (a b c d : Fin 6) : m R d c b a = m R a b c d := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have e : frame R d c b a = (frame R a b c d).submatrix σ id := by
    apply Matrix.ext
    intro i
    apply congrFun
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [m,e,Matrix.det_permute]
  norm_num [m,σ,Equiv.Perm.sign_swap']

theorem Test.reindex (u : Test R) :
    Test (fun i => R (i+2)) ∧ Test (fun i => R (-1-i)) := by
  constructor
  · refine test_expansion (base R) ?_ u.f u.tq u.st u.h (mul_self_pos.mpr u.independent)
      u.L u.e u.q u.r
    have two (a b c d) : m R c d a b = m R a b c d := by
      rw [turn,turn,neg_neg]
    have once (a b c d) : -m R b c d a = m R a b c d := neg_eq_iff_eq_neg.mpr (turn ..)
    simp only [minors,base,Prod.mk.injEq]
    exact ⟨two ..,congrArg Neg.neg (two ..),turn ..,congrArg Neg.neg (two ..),
      once ..,two ..,turn ..,once ..,once ..⟩
  obtain ⟨x,z,w,a,e,f,h,l,rel,px,pz,pw,_⟩ := u.relations
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ew,ez,ex⟩ := rel.values
  refine test_expansion (base R) (a:=m R 0 1 2 4) (s:=-m R 0 1 2 3) (t:=-m R 0 2 3 4)
    ?_ ?_ u.tq u.q ?_ ?_ u.L u.r u.st u.e
  · simp only [minors,base,Prod.mk.injEq]
    exact ⟨mirror ..,congrArg Neg.neg (mirror ..),mirror ..,congrArg Neg.neg (mirror ..),
      congrArg Neg.neg (mirror ..),mirror ..,mirror ..,congrArg Neg.neg (mirror ..),
      congrArg Neg.neg (mirror ..)⟩
  · rw [ew,mul_left_comm]; exact mul_pos pw u.L
  · rw [ez,mul_left_comm]; exact mul_pos pz u.L
  · rw [ex,mul_left_comm]; exact mul_pos px u.L

theorem Certified.one (u : Certified v) : Certified (shift v 1) := by
  rcases u with p|p
  · right
    have e : ordinary (shift (shift v 1) 1) = fun i => ordinary v (i+2) := by
      funext i
      simp only [ordinary,Function.comp_apply,shift]
      congr 2
      abel
    rw [e]
    exact p.reindex.1
  exact Or.inl p

theorem Certified.rotate (u : Certified v) (k : Fin 6) : Certified (fun i => v (i+k)) := by
  induction k using Fin.induction with
  | zero => simpa using u
  | succ i ih =>
    have a : shift (fun j => v (j+i.castSucc)) 1 = fun j => v (j+i.succ) := by
      funext j
      simp only [shift,add_assoc,add_comm (1 : Fin 6),Fin.coeSucc_eq_succ]
    exact a ▸ ih.one

theorem Certified.reverse (u : Certified v) : Certified (fun i => v (-i)) := by
  rcases u with p|p
  · right
    have e : ordinary (shift (fun i => v (-i)) 1) = fun i => ordinary v (-1-i) := by
      funext i
      simp only [ordinary,Function.comp_apply,shift]
      congr 2
      abel
    rw [e]
    exact p.reindex.2
  left
  have e : ordinary (fun i => v (-i)) = fun i => ordinary (shift v 1) (-1-i) := by
    funext i
    simp only [ordinary,Function.comp_apply,shift]
    congr 2
    abel
  rw [e]
  exact p.reindex.2

theorem of_cyclic (K : Knot) (t : Fin 6 → ℝ) (asc : StrictMono t) (span : t 5 < t 0 + 1)
    (h : Certified (K.curve ∘ t)) : HasCertificate K := by
  obtain ⟨u,k,sorted,bounds,vertices⟩ := normalize_turn K t asc span
  exact ⟨u,sorted,bounds,vertices.symm ▸ h.rotate k⟩

end
end Tame.Minor

end
