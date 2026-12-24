module
public import FlatLoop
public import CircleNeighbors

@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)
open Filter Tower
def neighbor (i j : D.V) : Prop :=
  i ≠ j ∧ ∃ x ∈ range γ, x ∈ D.star i ∧ x ∈ D.star j

def curveCoord (s : T) := (D.e.symm (γ s)).val

theorem curveCoord_embedding (em : IsClosedEmbedding γ) : IsEmbedding D.curveCoord :=
  IsEmbedding.subtypeVal.comp (D.e.symm.isEmbedding.comp em.isEmbedding)

theorem curveCoord_mem (s : T) : D.curveCoord s ∈ D.K.points :=
  (D.e.symm (γ s)).property

theorem curveCoord_small (s : T) : ({i | D.curveCoord s i ≠ 0} : Set D.V).ncard ≤ 2 :=
  D.mdim (D.e.symm (γ s)) (by rw [D.e.apply_symm_apply]; exact mem_range_self _)

theorem curve_face (s : T) (u : D.V → ℝ) (hu : u ∈ D.K.points)
    (sub : ∀ i, D.curveCoord s i = 0 → u i = 0) : ∃ t, D.curveCoord t = u := by
  let y : ↥D.K.points := ⟨u,hu⟩
  obtain ⟨W,hw⟩ := D.marked
  have supp := (hw (D.e.symm (γ s))).mp (by rw [D.e.apply_symm_apply]; exact mem_range_self _)
  obtain ⟨t,e⟩ := (hw y).mpr fun i hi => supp i (mt (sub i) hi)
  refine ⟨t,?_⟩
  unfold curveCoord
  rw [e,D.e.symm_apply_apply]

theorem curve_vertex (i : D.V) (mem : (D.star i ∩ range γ).Nonempty) :
    ∃ s, D.curveCoord s i = 1 ∧ ∀ j, j ≠ i → D.curveCoord s j = 0 := by
  classical
  obtain ⟨_,hx,t,rfl⟩ := mem
  have p : 0 < D.curveCoord t i := hx
  obtain ⟨s,e⟩ := D.curve_face t _ (D.K.vertex_mem (D.curveCoord_mem t) p.ne')
    (fun j h => ite_eq_right (fun e : j = i => p.ne' (e ▸ h)))
  exact ⟨s,by rw [e]; exact if_pos rfl,fun j n => by rw [e]; exact if_neg n⟩

theorem neighbor_iff_near (em : IsClosedEmbedding γ) {i : D.V} {s : T}
    (off : ∀ k, k ≠ i → D.curveCoord s k = 0) (j : D.V) :
    D.neighbor i j ↔ ∀ W ∈ 𝓝 s, ∃ t ∈ W, j ≠ i ∧
      0 < D.curveCoord t i ∧ 0 < D.curveCoord t j := by
  constructor
  · rintro ⟨n,_,⟨z,rfl⟩,hi,hj⟩ W hw
    have pi : 0 < D.curveCoord z i := hi
    have pj : 0 < D.curveCoord z j := hj
    rw [(D.curveCoord_embedding em).isInducing.nhds_eq_comap,mem_comap] at hw
    obtain ⟨U,hu,sub⟩ := hw
    obtain ⟨y,hy,m,keep⟩ := D.K.near_face (D.curveCoord_mem s) (D.curveCoord_mem z)
      (fun k h => off k (fun e => pi.ne' (e ▸ h))) hu
    obtain ⟨t,e⟩ := D.curve_face z y m fun k => (keep k).mpr
    have pos (k) (p : 0 < D.curveCoord z k) : 0 < y k :=
      lt_of_le_of_ne (D.K.nonneg _ m k) (fun h => p.ne' ((keep k).mp h.symm))
    refine ⟨t,sub (show D.curveCoord t ∈ U from e.symm ▸ hy),n.symm,?_⟩
    rw [e]
    exact ⟨pos i pi,pos j pj⟩
  intro h
  obtain ⟨t,_,n,hi,hj⟩ := h univ univ_mem
  exact ⟨n.symm,γ t,mem_range_self _,hi,hj⟩

theorem valence
    (em : IsClosedEmbedding γ) (i : D.V) (mem : (D.star i ∩ range γ).Nonempty) :
    ∃ a b : D.V, a ≠ b ∧ ∀ j, D.neighbor i j ↔ j = a ∨ j = b := by
  obtain ⟨s,one,off⟩ := D.curve_vertex i mem
  have e := D.curveCoord_embedding em
  obtain ⟨a,b,ne,localBranches⟩ := circle_neighbors D.curveCoord e.continuous e.injective
    (fun t => D.K.nonneg _ (D.curveCoord_mem t)) (fun t => D.K.total _ (D.curveCoord_mem t))
    D.curveCoord_small i s one
  exact ⟨a,b,ne,fun j => (D.neighbor_iff_near em off j).trans (localBranches j)⟩

end
end WeakSakuma.FlatLoop
end
