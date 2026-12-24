module
public import WeakSakuma
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace WeakSakuma.Position
open Set Filter Topology
noncomputable section

def vol (u v w : R3) : ℝ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  u.2.1 * (v.2.2*w.1 - v.1*w.2.2) +
  u.2.2 * (v.1*w.2.1 - v.2.1*w.1)

theorem vol_cont {Y : Type*} [TopologicalSpace Y] {u v w : Y → R3}
    (a : Continuous u) (b : Continuous v) (c : Continuous w) :
    Continuous fun y => vol (u y) (v y) (w y) := by
  unfold vol
  fun_prop

def axes : R3 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u := ![u.1,u.2.1,u.2.2]
  map_add' x y := (Matrix.vec3_add x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2).symm
  map_smul' a x := (Matrix.smul_vec3 a x.1 x.2.1 x.2.2).symm

theorem axes_injective : Function.Injective axes := fun _ _ h =>
  Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

open Matrix in
theorem vol_axes (u v w : R3) : vol u v w = axes u ⬝ᵥ axes v ⨯₃ axes w := by
  rw [vec3_dotProduct]
  rfl

variable {V : Type} {W : Set V}

structure Test (W : Set V) where
  i : V
  j : V
  k : V
  a : V
  b : V
  c : V
  wi : i ∈ W
  wj : j ∈ W
  wk : k ∈ W
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  fa : a ≠ i ∧ a ≠ j ∧ a ≠ k
  fb : b ≠ i ∧ b ≠ j ∧ b ≠ k
  fc : c ≠ i ∧ c ≠ j ∧ c ≠ k

instance tests_finite [Finite V] : Finite (Test W) := by
  apply Finite.of_injective (fun e : Test W => (e.i,e.j,e.k,e.a,e.b,e.c))
  rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ eq
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

namespace Test
variable (e : Test W)

def value (p : V → R3) := vol (p e.i-p e.a) (p e.j-p e.b) (p e.k-p e.c)

theorem open_good : IsOpen {p | e.value p ≠ 0} :=
  isOpen_ne_fun (vol_cont ((continuous_apply _).sub (continuous_apply _))
    ((continuous_apply _).sub (continuous_apply _))
    ((continuous_apply _).sub (continuous_apply _))) continuous_const

theorem avoid {U : Set (V → R3)} (op : IsOpen U) {p : V → R3} (hp : p ∈ U) :
    ∃ q ∈ U, EqOn q p Wᶜ ∧ e.value q ≠ 0 := by
  classical
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![axes (p e.i-p e.a),axes (p e.j-p e.b),axes (p e.k-p e.c)]
  let dir (v : V) : R3 := if v = e.i then (1,0,0) else if v = e.j then (0,1,0)
    else if v = e.k then (0,0,1) else 0
  let q (t : ℝ) := p + t • dir
  have near : q ⁻¹' U ∈ 𝓝 0 :=
    (show Continuous q from continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (op.mem_nhds (by simpa [q] using hp))
  obtain ⟨t,ht,good⟩ := (infinite_of_mem_nhds 0 near).exists_notMem_finite (Matrix.finite_spectrum (-A))
  refine ⟨q t,ht,?_,?_⟩
  · intro v hv
    have i : v ≠ e.i := fun h => hv (h.symm ▸ e.wi)
    have j : v ≠ e.j := fun h => hv (h.symm ▸ e.wj)
    have k : v ≠ e.k := fun h => hv (h.symm ▸ e.wk)
    simp [q,dir,i,j,k]
  have u := spectrum.notMem_iff.mp good
  rw [sub_neg_eq_add,add_comm,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at u
  rw [value,vol_axes,triple_product_eq_det]
  have eq : Matrix.of ![axes (q t e.i-q t e.a),axes (q t e.j-q t e.b),axes (q t e.k-q t e.c)] =
      A + algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) t := by
    simp only [q,Pi.add_apply,Pi.smul_apply,dir,ite_true,ite_eq_right e.ij.symm,ite_eq_right e.ik.symm,
      ite_eq_right e.jk.symm,ite_eq_right e.fa.1,ite_eq_right e.fa.2.1,ite_eq_right e.fa.2.2,ite_eq_right e.fb.1,
      ite_eq_right e.fb.2.1,ite_eq_right e.fb.2.2,ite_eq_right e.fc.1,ite_eq_right e.fc.2.1,ite_eq_right e.fc.2.2,
      smul_zero,add_zero,add_sub_right_comm]
    have add (a b c d f g : Fin 3 → ℝ) :
        Matrix.of ![a,b,c] + Matrix.of ![d,f,g] = Matrix.of ![a+d,b+f,c+g] :=
      congrArg Matrix.of (Matrix.vec3_add a b c d f g)
    rw [Matrix.algebraMap_eq_diagonal,Matrix.diagonal_fin_three,add]
    simp [axes]
  exact (congrArg Matrix.det eq).trans_ne u

end Test

def Generic (W : Set V) (p : V → R3) := ∀ e : Test W, e.value p ≠ 0

theorem simultaneous [Finite V] (W : Set V) {U : Set (V → R3)}
    (op : IsOpen U) {p : V → R3} (hp : p ∈ U) :
    ∃ q ∈ U, EqOn q p Wᶜ ∧ Generic W q := by
  have aux (S : Set (Test W)) (finite : S.Finite) :
      ∃ q ∈ U, EqOn q p Wᶜ ∧ ∀ e ∈ S, e.value q ≠ 0 := by
    induction S,finite using Set.Finite.induction_on with
    | empty => exact ⟨p,hp,fun _ _ => rfl,by simp⟩
    | @insert e S _ fin ih =>
      obtain ⟨q,hq,eq,g⟩ := ih
      have isopen : IsOpen (U ∩ ⋂ a ∈ S, {x | a.value x ≠ 0}) :=
        op.inter (fin.isOpen_biInter fun a _ => a.open_good)
      obtain ⟨r,⟨hr,good⟩,er,gr⟩ := e.avoid isopen
        (p := q) ⟨hq,mem_iInter₂.mpr g⟩
      refine ⟨r,hr,er.trans eq,fun a ha => ?_⟩
      rcases mem_insert_iff.mp ha with rfl|h
      · exact gr
      exact mem_iInter₂.mp good a h
  obtain ⟨q,hq,eq,g⟩ := aux univ finite_univ
  exact ⟨q,hq,eq,fun e => g e (mem_univ e)⟩

end
end WeakSakuma.Position
end
