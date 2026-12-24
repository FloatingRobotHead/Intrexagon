module
public import VertexLink
public import DiskMarked

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_chart
    (v : D.V) [DecidableEq (D.Neighbor v)]
    (t : Overlap (linkFamily D.star v) 3) {a b c : D.Neighbor v}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : t.val = {a,b,c}) :
    ∃ t : Simplicial.Chart (D.linkMark v) a b c, SimplexForm (D.linkProjection v ∘ t.f) := by
  let p : D.Neighbor v → D.V := fun i => i.val
  have pinj : Injective p := Subtype.val_injective
  obtain ⟨x,hx⟩ := t.property.2
  rw [eq] at hx
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at hx
  have nodes : ∀ i ∈ ({p a,p b,p c} : Set D.V), x ∈ D.star i :=
    forall_mem_insert.mpr ⟨hx.1.2,forall_mem_insert.mpr ⟨hx.2.1.2,
      forall_mem_singleton.mpr hx.2.2.2⟩⟩
  obtain ⟨u,lin⟩ := D.project_cells
  obtain ⟨ch,form⟩ := D.K.chart_form D.e (f := P.e ∘ H.r.q) lin
    (pinj.ne ab) (pinj.ne ac) (pinj.ne bc) x nodes
  have opp (w : Simplex) : ch.f w ∈ D.opposite v := by
    refine ⟨⟨x,hx.1.1,fun i hi => nodes i ((ch.mem w).2 hi)⟩,?_⟩
    intro hv
    have h : v ∈ ({p a,p b,p c} : Set D.V) := (ch.mem w).2 hv
    simp only [mem_insert_iff,mem_singleton_iff] at h
    exact h.elim (Ne.symm a.property.1)
      (fun h => h.elim (Ne.symm b.property.1) (Ne.symm c.property.1))
  let g := (D.opposite v).codRestrict ch.f opp
  have emb : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp ch.emb
  have labels (w : Simplex) (i : D.Neighbor v) :
      i ∈ D.linkMark v (g w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    simpa only [pinj.eq_iff] using! ch.labels w (p i)
  refine ⟨⟨ab,ac,bc,g,emb,?_,labels⟩,form⟩
  rw [show range g = Subtype.val ⁻¹' range ch.f from range_codRestrict opp,ch.image]
  ext y
  exact and_congr (iff_of_true (D.asLoop.mark_nonempty y.val) (D.link_ne v y))
    (D.link_support v {a,b,c} {p a,p b,p c} (fun i => by
      simp only [mem_insert_iff,mem_singleton_iff,p,Subtype.val_inj]) y).symm

end
end WeakSakuma.Presentation.Rise.Triangulation
end
