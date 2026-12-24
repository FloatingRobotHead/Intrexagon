module
public import TetraConnected
public import TetraSides
public import StarExact
public import LinkEuler
public import FaceCount
public import BoundaryCofaces
public import RelativeRank
public import InducedChain
public import BoundaryParity
public import BoundaryCount
public import TetraConstant

@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal Module
open scoped Classical
noncomputable section

namespace Terminal

namespace Numbered
variable {V X : Type} [Fintype V] {U : V → Set X} {W : Set V}
  (S : Numbered U) (B : Numbered (induced U W))

omit [Fintype V] in
theorem nv : Nat.card V = S.sk.v := (Nat.card_congr S.v.symm).trans (Nat.card_fin _)
omit [Fintype V] in
theorem ne : Nat.card (Overlap U 2) = S.sk.e := (Nat.card_congr S.E.symm).trans (Nat.card_fin _)
omit [Fintype V] in
theorem nf : Nat.card (Overlap U 3) = S.sk.f := (Nat.card_congr S.T.symm).trans (Nat.card_fin _)

abbrev edges := indexMap U W S.E B.E
abbrev faces := indexMap U W S.T B.T

omit [Fintype V] in
theorem restrict_chain (x : Vec S.sk.e) :
    S.sk.d₁ x ∘ S.faces B = B.sk.d₁ (x ∘ S.edges B) :=
  induced_chain U W S.sk B.sk S.E S.T B.E B.T S.sides B.sides S.dis B.dis x

variable (pair : ∀ t : Overlap U 3,
  {s : Overlap U 4 | t.val ⊆ s.val}.ncard = if (↑t.val : Set V) ⊆ W then 1 else 2)
include pair

include S in
theorem even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ B.sk.sidesOf t)).card := by
  have p (t : Fin S.sk.f) : {s : Overlap U 4 | t ∈ facets S.T s}.ncard =
      if t ∈ range (S.faces B) then 1 else 2 := by
    simp only [mem_facets,faces,index_range]
    exact pair _
  exact boundary_even_incidence S.sk B.sk (facets S.T) (tetra_parity S.sk S.E S.T S.sides S.dis)
    (S.faces B) (S.edges B) p (S.restrict_chain B) B.dis

theorem link_bound (ex : ∀ v, CoversExact (linkFamily U v))
    (tet : ∀ v, ∃ s : Overlap U 4, v ∈ s.val) :
    2 * (S.sk.chi - Nat.card (Overlap U 4)) ≤ (B.sk.v : ℤ) - B.sk.f + B.sk.f / 2 := by
  have p (v : V) (h : v ∉ W) (t : Overlap U 3) (hv : v ∈ t.val) :
      {s : Overlap U 4 | t.val ⊆ s.val}.ncard = 2 := by
    rw [pair,if_neg (fun a => h (a hv))]
  have count := link_euler U W ex tet p
  have faces' := face_count U W pair
  change 4 * (Nat.card (Overlap U 4) : ℤ) + Nat.card (Overlap (induced U W) 3) =
      2 * Nat.card (Overlap U 3) at faces'
  rw [S.nv,← Nat.card_coe_set_eq,B.nv,S.ne,S.nf] at count
  rw [B.nf,S.nf] at faces'
  unfold Skeleton.chi
  omega

variable (conn : ∀ w : Overlap U 4 → Bit, (∀ i j, (∃ t : Overlap U 3,
    t.val ⊆ i.val ∧ t.val ⊆ j.val) → w i = w j) → ∀ i j, w i = w j)
include conn

theorem relative_lower [Nonempty (Overlap U 4)] (ex : S.sk.AllExact) (pop : Nonempty (Fin S.sk.v)) :
    (B.sk.b₂ : ℤ) ≤ S.sk.chi - Nat.card (Overlap U 4) := by
  letI := Fintype.ofFinite (Overlap U 4)
  let A : RelativeRows S.sk B.sk (Overlap U 4) := {
    rows := LinearMap.pi fun s => ∑ i ∈ facets S.T s, readBit i
    bd := LinearMap.pi fun t => readBit (S.faces B t)
    onto := by
      intro y
      refine ⟨Function.extend (S.faces B) y 0,?_⟩
      exact funext fun t => (S.faces B).injective.extend_apply y 0 t
    cycles := by
      intro x
      funext s
      simp only [LinearMap.pi_apply,LinearMap.sum_apply]
      exact tetra_parity S.sk S.E S.T S.sides S.dis s x
    chain := fun x => ⟨_,S.restrict_chain B x⟩
    constant := by
      intro w step
      apply tet_constant U W S.T (S.faces B) (index_range U W S.T B.T) pair conn w
      intro i j same
      apply step
      obtain ⟨t,h,e⟩ := same
      refine ⟨t,?_,e⟩
      funext s
      simp only [LinearMap.pi_apply,LinearMap.sum_apply]
      exact congrFun h s }
  exact A.lower ex pop

theorem sharp [Nonempty (Overlap U 4)] (ex : S.sk.AllExact) (pop : Nonempty (Fin S.sk.v))
    (localEx : ∀ v, CoversExact (linkFamily U v)) (tet : ∀ v, ∃ s : Overlap U 4, v ∈ s.val)
    (cover : ∀ w, ∃ a, w = B.sk.left a ∨ w = B.sk.right a)
    (faces' : ∀ i, ∃ t, i ∈ B.sk.sidesOf t) :
    B.sk.AllExact ∧ ∀ i, (Finset.univ.filter (fun t => i ∈ B.sk.sidesOf t)).card = 2 := by
  have par := S.even B pair
  have l := S.link_bound B pair localEx tet
  have r := S.relative_lower B pair conn ex pop
  have v := B.sk.boundary_vertex_rank B.tri B.dis cover faces' par
  have eq := B.sk.chi_defect
  have sub := Submodule.finrank_mono (B.sk.complex B.tri)
  unfold Skeleton.chi at eq
  obtain ⟨count,two⟩ := B.sk.boundary_count B.dis faces' par (by omega)
  exact ⟨B.sk.allExact_iff.mpr (Submodule.eq_of_le_of_finrank_eq
    (B.sk.complex B.tri) (by omega)).ge,two⟩

end Numbered
end Terminal
end
end WeakSakuma
end
