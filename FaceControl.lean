module
public import WholePair

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section
variable {V X : Type} [Fintype V] {K : Tower.Complex V} {S T : Finset V}

def coeffs (x : V → ℝ) : Finset V := Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem coeffs_mem {x : V → ℝ} {i : V} : i ∈ coeffs x ↔ x i ≠ 0 := by
  simp [coeffs]

def facetsAt (K : Tower.Complex V) (x : V → ℝ) :=
  {S : Finset V | S.card = 3 ∧ coeffs x ⊆ S ∧ present K S}

theorem core_of_coeffs {x : V → ℝ} (h : x ∈ K.points) (sub : coeffs x ⊆ S) :
    x ∈ K.core S :=
  ⟨h,fun _ hi => by_contra (fun n => hi (sub (coeffs_mem.mpr n)))⟩

variable [TopologicalSpace X] [T2Space X]

variable {p : ConnectedCover X} {a : WeakSakuma.T → X} {U : Set X}
  {q : X → R3} {D E : Upstairs p a U} (M : Mesh q D)

omit [T2Space X] in
theorem Mesh.movable (z : StandardDisk) (hz : ‖z.val‖ < M.b)
    {S : Finset M.V} (h : S ∈ facetsAt M.K (M.coord z).val) : (↑S : Set M.V) ⊆ M.W := by
  have op : IsOpen {x : ↥M.K.points | ‖(M.coord.symm x).val‖ < M.b} :=
    isOpen_lt M.coord.symm.continuous.subtype_val.norm continuous_const
  have mem : ‖(M.coord.symm (M.coord z)).val‖ < M.b := by simpa
  obtain ⟨u,hu,full⟩ := h.2.2
  have near := op.mem_nhds mem
  rw [IsInducing.subtypeVal.nhds_eq_comap,mem_comap] at near
  obtain ⟨U,hU,s⟩ := near
  obtain ⟨y,hy,m,keep⟩ := M.K.near_face (M.coord z).property hu
    (fun i e => by_contra fun n => full i (h.2.1 (coeffs_mem.mpr n)) e) hU
  intro i hi
  exact M.free _ (s (show (⟨y,m⟩ : ↥M.K.points) ∈ Subtype.val ⁻¹' U from hy)) _ (by
    rw [M.coord.apply_symm_apply]
    exact fun e => full i hi ((keep i).mp e))

end
end WeakSakuma.Position
end
