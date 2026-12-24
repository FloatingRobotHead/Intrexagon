module

public import Tame.Slide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Filter Topology
noncomputable section
variable {K : Knot}

theorem segment_of_line_component {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (conn : IsPreconnected C)
    {P V : E} (nv : V ≠ 0)
    (axis : ∀ X ∈ C, X - P ∈ Submodule.span ℝ {V})
    {X Y : E} (hx : X ∈ C) (hy : Y ∈ C) : segment ℝ X Y ⊆ C := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  let f (Z : E) := g (Z - P)
  have cf : Continuous f := g.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  let l := AffineMap.lineMap (k:=ℝ) P (V + P)
  have chart (Z) (hz : Z ∈ C) : l (f Z) = Z := by
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp (axis Z hz)
    have eq : f Z = r := by simp only [f,← e,map_smul,hg,smul_eq_mul,mul_one]
    rw [eq,AffineMap.lineMap_apply_module',add_sub_cancel_right,e,sub_add_cancel]
  rw [← chart X hx,← chart Y hy,← image_segment]
  rintro _ ⟨r,h,rfl⟩
  obtain ⟨Z,z,rfl⟩ := (conn.image f cf.continuousOn).convex.segment_subset
    (mem_image_of_mem f hx) (mem_image_of_mem f hy) h
  rwa [chart Z z]

def SeparatedTriples (K : Knot) (P : Fin 6 → Space) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    ¬ (segment ℝ (P i) (P j) ⊆ range K.curve ∧
       segment ℝ (P i) (P k) ⊆ range K.curve ∧
       segment ℝ (P j) (P k) ⊆ range K.curve)

theorem isClosed_segment_in_knot (K : Knot) (i j : Fin 6) :
    IsClosed {P : Fin 6 → Space | segment ℝ (P i) (P j) ⊆ range K.curve} := by
  have eq : {P : Fin 6 → Space | segment ℝ (P i) (P j) ⊆ range K.curve} =
      ⋂ r : Icc (0 : ℝ) 1, {P | P i + r.val • (P j - P i) ∈ range K.curve} := by
    ext P
    simp only [mem_setOf_eq,mem_iInter,segment_eq_image']
    constructor
    · exact fun h r => h ⟨r,r.property,rfl⟩
    · rintro h _ ⟨r,hr,rfl⟩
      exact h ⟨r,hr⟩
  rw [eq]
  exact isClosed_iInter fun r => (Ray.knot_compact K).isClosed.preimage
    ((continuous_apply i).add (((continuous_apply j).sub (continuous_apply i)).const_smul r.val))

theorem isOpen_separatedTriples (K : Knot) : IsOpen {P | SeparatedTriples K P} := by
  apply isOpen_iff_mem_nhds.mpr
  intro P hp
  change ∀ᶠ Q in 𝓝 P, SeparatedTriples K Q
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have cl := (isClosed_segment_in_knot K i j).inter
      ((isClosed_segment_in_knot K i k).inter (isClosed_segment_in_knot K j k))
    have ev := cl.isOpen_compl.eventually_mem (x := P) (hp i j k h.1 h.2.1 h.2.2)
    exact ev.mono fun _ hn _ _ _ => hn
  · exact Eventually.of_forall fun _ ij ik jk => (h ⟨ij,ik,jk⟩).elim

namespace Lift.Record
open Model
variable {p : ℝ} {v w : Point} (R : Record K p v w)

theorem noTriple_of_separated (sep : SeparatedTriples K R.P) : R.NoTriple := by
  rintro i j k ij ik jk onAxis ⟨eij,eik⟩
  let L := R.lineSection i j
  let C := connectedComponentIn L (R.P i)
  have inc : C ⊆ L := connectedComponentIn_subset _ _
  have points (r) : R.P r ∈ range K.curve := by
    obtain ⟨m,rfl⟩ := cyclicIndex_bijective.2 r
    exact ⟨R.t m,(R.at_time m).symm⟩
  have hi : R.P i ∈ C := mem_connectedComponentIn ⟨points i,by simp⟩
  have hj : R.P j ∈ C := by
    unfold C L
    rw [eij]
    exact mem_connectedComponentIn ⟨points j,Submodule.subset_span (by simp)⟩
  have hk : R.P k ∈ C := by
    unfold C L
    rw [eik]
    exact mem_connectedComponentIn ⟨points k,onAxis⟩
  have nv : R.P j - R.P i ≠ 0 := sub_ne_zero.mpr (R.injective.ne ij.symm)
  have seg {X Y} (hx : X ∈ C) (hy : Y ∈ C) : segment ℝ X Y ⊆ range K.curve :=
    (segment_of_line_component isPreconnected_connectedComponentIn (P := R.P i) nv
      (fun _ h => (inc h).2) hx hy).trans fun _ h => (inc h).1
  exact sep i j k ij ik jk ⟨seg hi hj,seg hi hk,seg hj hk⟩

end Lift.Record

end
end Tame

end
