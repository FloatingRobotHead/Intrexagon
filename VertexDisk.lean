module
public import TetraConnected
public import VertexInj
public import VertexRim
public import VertexChart

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_disk (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W) :
    PLFace (D.linkProjection v) univ {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  obtain ⟨N⟩ := numbered (linkFamily D.star v) (fun i => i.property.2)
  obtain ⟨free,thin,exactOn⟩ := D.vertex_exact cf charts v bd hv N
  have dual : N.sk.dualConnected Finset.univ := by
    let E := vertex_faces D.star v N
    obtain ⟨s,hs⟩ := D.vertex_cofaces cf charts v
    refine ⟨⟨E ⟨s,hs⟩,Finset.mem_univ _⟩,?_⟩
    rintro C ⟨i,hi⟩ sub
    obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset sub
    by_contra bad

    have same := D.constant_on_stars cf charts {v} (by simp)
      (by simpa using! D.K.star_open D.e v) (by simpa using! D.K.star_preconnected D.e v)
      (fun u h => E ⟨u,h (mem_singleton v)⟩ ∈ C) (by
        intro a u b w t ht ha hb
        have edge := vertex_sides D.star v N ⟨t,ht (mem_singleton v)⟩
        apply propext
        have step {k l} (sk : vertex_edges D.star v N ⟨t,ht (mem_singleton v)⟩ ∈ N.sk.sidesOf k)
            (sl : vertex_edges D.star v N ⟨t,ht (mem_singleton v)⟩ ∈ N.sk.sidesOf l)
            (ck : k ∈ C) : l ∈ C :=
          by_contra fun n => bad ⟨_,k,ck,l,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,n⟩,sk,sl⟩
        have sa := (edge ⟨a,u (mem_singleton v)⟩).mpr ha
        have sb := (edge ⟨b,w (mem_singleton v)⟩).mpr hb
        exact ⟨step sa sb,step sb sa⟩)
    have eq := same _ (singleton_subset_iff.mpr (E.symm i).property)
      _ (singleton_subset_iff.mpr (E.symm j).property)
    change (E (E.symm i) ∈ C) = (E (E.symm j) ∈ C) at eq
    rw [E.apply_symm_apply,E.apply_symm_apply] at eq
    exact hj (eq.mp hi)
  have inj : Injective (D.linkProjection v) :=
    fun x y e => Subtype.ext (D.closedStar_inj v x.property.1 y.property.1 e)
  obtain ⟨all,rim⟩ := D.vertex_rim cf charts v bd hv N
  letI : DecidableEq (D.Neighbor v) := fun a b => Classical.propDecidable (a = b)
  have disk := N.pl_recognize (D.linkMark v) (D.linkProjection v) (.inl inj)
    (fun t => D.vertex_chart v (N.T t)) dual free thin exactOn
  rwa [all,rim] at disk

end
end WeakSakuma.Presentation.Rise.Triangulation
end
