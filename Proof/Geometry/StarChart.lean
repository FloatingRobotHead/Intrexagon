module
public import TetraStar

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Function Topology Radial Terminal
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X]
    (K : Tower.Complex V) (e : ↥K.points ≃ₜ X)

theorem star_coordinates [DecidableEq V] {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : X) (hx : ∀ i ∈ ({a,b,c} : Set V), 0 < (e.symm x).val i) :
    ∃ t : Simplicial.Chart (fun y => {i | 0 < (e.symm y).val i}) a b c,
      ∀ w : Simplex, (e.symm (t.f w)).val = fun i =>
        (if i = a then 1 - (w.val.1 + w.val.2) else 0) +
        (if i = b then w.val.1 else 0) + (if i = c then w.val.2 else 0) := by
  have pos (y : X) (i : V) : 0 < (e.symm y).val i ↔ (e.symm y).val i ≠ 0 :=
    (K.nonneg _ (e.symm y).property i).lt_iff_ne.trans ne_comm
  let mark (y : X) := {i | 0 < (e.symm y).val i}
  let u (w : Simplex) (i : V) :=
    (if i = a then 1 - (w.val.1 + w.val.2) else 0) +
    (if i = b then w.val.1 else 0) + (if i = c then w.val.2 else 0)
  have outside (w : Simplex) (i : V) (h : i ∉ ({a,b,c} : Set V)) : u w i = 0 := by
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
    simp [u,h.1,h.2.1,h.2.2]
  have mem (w : Simplex) : u w ∈ K.points := by
    apply K.face _ (e.symm x).property
    · intro i
      obtain ⟨m,n,k⟩ := w.property
      exact add_nonneg (add_nonneg (ite_nonneg (sub_nonneg.mpr k) le_rfl)
        (ite_nonneg m le_rfl)) (ite_nonneg n le_rfl)
    · simp [u,Finset.sum_add_distrib,add_assoc,sub_add_cancel]
    intro i h
    apply outside
    intro hi
    exact ((pos x i).mp (hx i hi)) h
  let g : Simplex → ↥K.points := fun w => ⟨u w,mem w⟩
  have cont : Continuous g := by
    have form : u = fun w : Simplex => (1 - (w.val.1 + w.val.2)) • vertex a +
        w.val.1 • vertex b + w.val.2 • vertex c := by
      funext w i
      simp [u,vertex,mul_ite]
    apply Continuous.subtype_mk
    rw [form]
    fun_prop
  have wa (w : Simplex) : u w a = 1 - (w.val.1 + w.val.2) := by simp [u,ab,ac]
  have wb (w : Simplex) : u w b = w.val.1 := by simp [u,ab.symm,bc]
  have wc (w : Simplex) : u w c = w.val.2 := by simp [u,ac.symm,bc.symm]
  let map := e ∘ g
  have emb : IsEmbedding map := by
    let read := fun z : ↥K.points => (z.val b,z.val c)
    have eq : read ∘ g = Subtype.val := funext fun w => Prod.ext (wb w) (wc w)
    apply e.isEmbedding.comp
    apply IsEmbedding.of_comp cont (g := read) (((continuous_apply b).comp continuous_subtype_val).prodMk
      ((continuous_apply c).comp continuous_subtype_val))
    rw [eq]
    exact .subtypeVal
  have label (w : Simplex) (i : V) :
      i ∈ mark (map w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    change 0 < (e.symm (e (g w))).val i ↔ _
    rw [pos,e.symm_apply_apply]
    change u w i ≠ 0 ↔ _
    by_cases ia : i = a
    · subst i
      rw [wa,ne_eq,sub_eq_zero,eq_comm]
      simp [ab,ac]
    by_cases ib : i = b
    · subst i
      simp [wb,ab.symm,bc]
    by_cases ic : i = c
    · subst i
      simp [wc,ac.symm,bc.symm]
    simp [u,ia,ib,ic]
  refine ⟨⟨ab,ac,bc,map,emb,?_,label⟩,
    fun w => congrArg Subtype.val (e.symm_apply_apply (g w))⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w,rfl⟩
    refine ⟨K.star_exists e _,fun i hi => ?_⟩
    exact ((label w i).mp hi).imp And.left (fun h => h.imp And.left And.left)
  intro y hy
  have sub : mark y ⊆ {a,b,c} := hy.2
  let z := e.symm y
  have out (i : V) (h : i ∉ ({a,b,c} : Set V)) : z.val i = 0 :=
    by_contra fun ne => h (sub ((pos y i).mpr ne))
  have sum : z.val a + (z.val b + z.val c) = 1 := by
    have tot : ∑ i ∈ ({a,b,c} : Finset V), z.val i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ h => out i (by simpa using h))).trans
        (K.total _ z.property)
    simpa [ab,ac,bc] using tot
  have nn := K.nonneg _ z.property
  let w : Simplex := ⟨(z.val b,z.val c),nn b,nn c,by
    change z.val b + z.val c ≤ 1
    exact (le_add_of_nonneg_left (nn a)).trans_eq sum⟩
  have val : g w = z := by
    apply Subtype.ext
    funext i
    change u w i = z.val i
    by_cases ia : i = a
    · rw [ia,wa]
      change 1 - (z.val b + z.val c) = z.val a
      exact sub_eq_of_eq_add sum.symm
    by_cases ib : i = b
    · rw [ib,wb]
    by_cases ic : i = c
    · rw [ic,wc]
    have miss : i ∉ ({a,b,c} : Set V) := by simp [ia,ib,ic]
    rw [outside _ _ miss,out _ miss]
  exact ⟨w,(congrArg e val).trans (e.apply_symm_apply y)⟩

end
end WeakSakuma.Tower.Complex

namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)
open Terminal
def mark (x : X) : Set D.V := {i | x ∈ D.star i}

theorem mark_nonempty (x : X) : (D.mark x).Nonempty := D.K.star_exists D.e x

end
end WeakSakuma.FlatLoop
end
