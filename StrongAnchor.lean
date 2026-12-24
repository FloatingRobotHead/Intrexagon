module

public import ArmEndBase
public import StrongGrid
public import ReflectSparse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model Metric
noncomputable section
variable {K : Knot} {D : ConeTest K}

def sectionBox (I : Set Space) : Set FourPoints := {v | ∀ i, v i ∈ I}

theorem sectionBox_compact {P I : Set Space} (sec : SectionInterval K P I) (hp : IsClosed P) :
    IsCompact (sectionBox I) :=
  isCompact_pi_infinite fun _ => (knot_compact K).of_isClosed_subset (sec.isClosed hp)
    (sec.subset.trans inter_subset_left)

theorem Marked.unique_plane (h : Marked D) {Q : Set Space}
    (hp : P ∈ Support.planes K) (hq : Q ∈ Support.planes K)
    {v : FourPoints} (hv : v ∈ D.B) (pv : v ∈ InPlane P) (qv : v ∈ InPlane Q) : P = Q := by
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hv
  exact unique_carrier (h.reg.good _ hz) (h.one _ hz) hp hq pv qv

theorem Marked.all_on (h : Marked D) (hp : P ∈ Support.planes K)
    (z : D.S) (on : (D.base z).val ∈ InPlane P) :
    (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧ SparseSix K (timesOf D.hw D.hs z.val) P := by
  obtain ⟨Q,hq,six,sp⟩ := h.reg.sparse _ z.property
  have e := h.unique_plane hp hq (D.base z).property on (carries_of_six (z := z.val) six)
  subst Q
  exact ⟨six,sp⟩

private theorem Marked.anchors (h : Marked D) :
    ∃ L : Set (Set Space × ℝ), L.Finite ∧ (∀ q ∈ L, q.1 ∈ Support.planes K) ∧
      ∀ P ∈ Support.planes K, ∀ v ∈ D.B, v ∈ InPlane P →
        ∃ r, (P,r) ∈ L ∧ ∃ j, v j ∈ connectedComponentIn (range K.curve ∩ P) (K.curve r) := by
  let t := timesOf (τ := D.τ) D.hw D.hs
  let labels := {q : Set Space × ℝ | q.1 ∈ Support.planes K ∧ K.curve q.2 ∈ q.1}
  let patch (q : Set Space × ℝ) := interior {z | z ∈ D.S →
    (∀ i, K.curve (t z i) ∈ q.1) ∧
    ∃ j, t z (frameIndex j) ∈ connectedComponentIn (K.curve ⁻¹' q.1) q.2}
  have cover : D.S ⊆ ⋃ q ∈ labels, patch q := by
    intro z hz
    obtain ⟨P,p,on,sp⟩ := h.reg.sparse z hz
    obtain ⟨E⟩ := plane_equation (K:=K) ⟨P,p⟩
    have hit : ∃ j, K.curve (t z (frameIndex j)) ∉ K.activeImage P := by
      obtain ⟨i,j,_,cov⟩ := sp
      have pick : ∀ i j : Fin 6, ∃ k : Fin 4, ∃ u, modelToCyclic u = frameIndex k ∧ u ≠ i ∧ u ≠ j :=
        by decide
      obtain ⟨k,u,eq,ui,uj⟩ := pick i j
      exact ⟨k,fun h => (cov u (by rwa [eq])).elim ui uj⟩
    obtain ⟨j,hj⟩ := hit
    have flat := flat_of_inactive (listed_closed p) (on (frameIndex j)) hj
    have keep := connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.mp flat)
    have cont := (continuous_apply (frameIndex j)).comp (timesOf_cont (τ := D.τ) D.hw D.hs)
    refine mem_iUnion₂.mpr ⟨(P,t z (frameIndex j)),⟨p,on _⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [D.near_plane (x := ⟨z,hz⟩) E h.reg on sp,
      (cont.tendsto z).eventually (Filter.eventually_mem_set.mpr keep)] with y stay m hy
    exact ⟨stay hy,j,m⟩
  obtain ⟨L,sub,fin,all⟩ := D.compact.elim_finite_subcover_image (fun _ _ => isOpen_interior) cover
  refine ⟨L,fin,fun _ hq => (sub hq).1,?_⟩
  rintro P hp _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ v
  obtain ⟨⟨Q,r⟩,hq,loc⟩ := mem_iUnion₂.mp (all hz)
  have hp' : Q ∈ Support.planes K := (sub hq).1
  obtain ⟨on,j,hj⟩ := interior_subset loc hz
  have e := h.unique_plane hp' hp (D.base ⟨z,hz⟩).property (carries_of_six (z := z) on) v
  subst P
  refine ⟨r,hq,j,?_⟩
  rw [← six_frame K D.hw D.hs z.1 z.2.1 z.2.2.1 j,K.section_lift (listed_closed hp') (sub hq).2]
  exact mem_image_of_mem K.curve hj

theorem Marked.strongPlanes (h : Marked D) :
    ∃ L : Set (Set Space), L.Finite ∧ L ⊆ Support.planes K ∧
      ∀ P ∈ Support.planes K, ∀ v ∈ D.B, v ∈ InPlane P → P ∈ L := by
  obtain ⟨L,fin,sub,all⟩ := h.anchors
  refine ⟨_,fin.image Prod.fst,image_subset_iff.mpr sub,?_⟩
  intro P hp v hv on
  obtain ⟨r,hr,_⟩ := all P hp v hv on
  exact ⟨(P,r),hr,rfl⟩

theorem Marked.sections_finite (h : Marked D) :
    {I : Set Space | ∃ P ∈ Support.planes K, SectionInterval K P I ∧
      (D.B ∩ sectionBox I).Nonempty}.Finite := by
  obtain ⟨L,fin,_,all⟩ := h.anchors
  apply (fin.image (fun q => connectedComponentIn (range K.curve ∩ q.1) (K.curve q.2))).subset
  rintro I ⟨P,hp,si,v,hv,m⟩
  obtain ⟨r,hr,j,hj⟩ := all P hp v hv (fun i => si.on_plane (m i))
  exact ⟨(P,r),hr,(connectedComponentIn_eq hj).trans (si.join (m j)).symm⟩

end
end Tame.Ray.Box

end
