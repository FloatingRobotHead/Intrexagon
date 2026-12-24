module
public import FaceChain
public import FaceBoundary
public import SimpleCycle
public import Triangulate

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Module
noncomputable section
variable (S : Skeleton)

def b₂ := finrank Bit (LinearMap.ker S.d₁.dualMap)

def vertexChain : Vec S.v →ₗ[Bit] Dual Bit (Vec S.f) :=
  ∑ t, (readBit (S.left (S.i t))).smulRight (readBit t)

theorem vertexChain_eval (x : Vec S.v) (y : Vec S.f) :
    S.vertexChain x y = ∑ t, x (S.left (S.i t)) * y t := by
  rw [vertexChain,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem vertexChain_atom (x : Vec S.v) (t : Fin S.f) :
    S.vertexChain x (atom t) = x (S.left (S.i t)) := by
  rw [vertexChain_eval]
  simp [atom,Pi.basisFun_apply,Pi.single_apply]

theorem vertex_constant {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀) (a : Fin S.e) :
    x (S.left a) = x (S.right a) := by
  exact cancel_bit (congrFun (LinearMap.mem_ker.mp h) a)

theorem triangle_constant_on (tri : S.Triangles) {x : Vec S.v} {t : Fin S.f}
    (h : ∀ i ∈ S.sidesOf t, x (S.left i) = x (S.right i)) {a : Fin S.e} (ha : a ∈ S.sidesOf t) :
    x (S.left (S.i t)) = x (S.left a) := by
  have ends {i u v} (e : S.Ends i u v) (m : i ∈ S.sidesOf t) : x (S.left i) = x u ∧ x (S.left i) = x v := by
    have eq := h i m
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,eq⟩
    exact ⟨eq,rfl⟩
  obtain ⟨u,v,w,e,f,g⟩ := tri t
  simp only [sidesOf,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · rfl
  · exact (ends e (by simp [sidesOf])).2.trans (ends f (by simp [sidesOf])).1.symm
  exact (ends e (by simp [sidesOf])).1.trans (ends g (by simp [sidesOf])).2.symm

theorem triangle_constant (tri : S.Triangles) {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀)
    {t : Fin S.f} {a : Fin S.e} (ha : a ∈ S.sidesOf t) :
    x (S.left (S.i t)) = x (S.left a) :=
  S.triangle_constant_on tri (fun i _ => S.vertex_constant h i) ha

theorem vertexChain_cycle (tri : S.Triangles) (dis : S.Distinct)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀) :
    S.vertexChain x ∈ LinearMap.ker S.d₁.dualMap := by
  apply LinearMap.mem_ker.mpr
  apply (Pi.basisFun Bit (Fin S.e)).ext
  intro a
  change S.vertexChain x (S.d₁ (atom a)) = 0
  rw [vertexChain_eval]
  have inc (t : Fin S.f) : x (S.left (S.i t)) * S.d₁ (atom a) t =
      if a ∈ S.sidesOf t then x (S.left a) else 0 := by
    rw [side_bit dis]
    split
    · rename_i ha
      rw [mul_one,S.triangle_constant tri h ha]
    rw [mul_zero]
  simp only [inc,← Finset.sum_filter,Finset.sum_const]
  obtain ⟨k,eq⟩ := even a
  rw [eq,add_smul,ZModModule.add_self]

theorem vertexChain_inj (tri : S.Triangles)
    (cover : ∀ v, ∃ i, v = S.left i ∨ v = S.right i)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t) :
    Set.InjOn S.vertexChain (LinearMap.ker S.d₀ : Set (Vec S.v)) := by
  intro x hx y hy eq
  funext v
  obtain ⟨i,hv⟩ := cover v
  obtain ⟨t,ht⟩ := faces i
  have e := DFunLike.congr_fun eq (atom t)
  rw [vertexChain_atom,vertexChain_atom,S.triangle_constant tri hx ht,
    S.triangle_constant tri hy ht] at e
  rcases hv with rfl|rfl
  · exact e
  rw [← S.vertex_constant hx i,← S.vertex_constant hy i,e]

theorem chi_defect :
    S.chi + (finrank Bit (LinearMap.ker S.d₁) : ℤ) =
      (finrank Bit (LinearMap.ker S.d₀) : ℤ) + S.b₂ + finrank Bit (LinearMap.range S.d₀) := by
  have dim := S.d₁.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq,
    finrank_pi,Fintype.card_fin] at dim
  have edge := S.edgeRank
  have vert := S.vertexRank
  unfold chi b₂
  omega

theorem exact_lower (ex : S.AllExact) (i : Fin S.v) : 1 + (S.b₂ : ℤ) ≤ S.chi := by
  have e := S.chi_defect
  have bound := Submodule.finrank_mono (S.allExact_iff.mp ex)
  have v := S.vertex_lower i
  omega

theorem closed_cycle (tri : S.Triangles) (dis : S.Distinct)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    (t : Fin S.f) : 0 < S.b₂ := by
  have h : (fun _ => (1 : Bit)) ∈ LinearMap.ker S.d₀ := by
    apply LinearMap.mem_ker.mpr
    funext a
    exact ZModModule.add_self 1
  refine (Module.finrank_pos_iff_exists_ne_zero (R := Bit) (M := ↥(LinearMap.ker S.d₁.dualMap))).mpr ?_
  refine ⟨⟨_,S.vertexChain_cycle tri dis even h⟩,fun e => (one_ne_zero : (1 : Bit) ≠ 0) ?_⟩
  exact (S.vertexChain_atom (fun _ => 1) t).symm.trans
    (DFunLike.congr_fun (congrArg Subtype.val e) (atom t))

variable (tri : S.Triangles) (dis : S.Distinct)
    (cover : ∀ v, ∃ i, v = S.left i ∨ v = S.right i)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
include tri dis cover faces even

theorem boundary_vertex_rank : finrank Bit (LinearMap.ker S.d₀) ≤ S.b₂ := by
  let f := (S.vertexChain.domRestrict (LinearMap.ker S.d₀)).codRestrict
    (LinearMap.ker S.d₁.dualMap) (fun x => S.vertexChain_cycle tri dis even x.property)
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (S.vertexChain_inj tri cover faces x.property y.property (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective inj

end
end WeakSakuma.Terminal.Skeleton
end
