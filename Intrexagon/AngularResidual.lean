module

public import Intrexagon.AngularWorld

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D E V W : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph TopologicalSpace

theorem approach_baire (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) :
    BaireMeasurableSet {A : C | Approach J K t A} := by
  let D (n : ℕ) := Metric.ball t (1 / (n + 1 : ℝ)) ∩ {i | depth J K t i < 0}
  have eq : {A : C | Approach J K t A} =
      ⋂ n, (Subtype.val : C → Pt) ⁻¹' (proj J K t '' D n) := by
    ext A
    change Approach J K t A ↔ _
    rw [Approach,Metric.nhds_basis_ball_inv_nat_succ.frequently_iff,mem_iInter]
    constructor
    · intro h n
      obtain ⟨i,m,d,e⟩ := h n trivial
      exact ⟨i,⟨m,d⟩,e⟩
    intro h n _
    obtain ⟨i,⟨m,d⟩,e⟩ := h n
    exact ⟨i,m,d,e⟩
  rw [eq]
  refine BaireMeasurableSet.iInter fun n => ?_
  have op : IsOpen (D n) := Metric.isOpen_ball.inter
    (isOpen_lt (depth_ct J K t) continuous_const)
  let _ := op.locallyCompactSpace
  have k : IsSigmaCompact (D n) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have c : ContinuousOn (proj J K t) (D n) := fun _ m =>
    (angle_ct (show depth J K t _ < 0 from m.2).ne).continuousWithinAt
  obtain ⟨B,h,w⟩ := k.image_of_continuousOn c
  rw [← w,preimage_iUnion]
  exact BaireMeasurableSet.iUnion fun j => BaireMeasurableSet.of_compl
    ((h j).isClosed.preimage continuous_subtype_val).isOpen_compl.baireMeasurableSet

theorem native_piece (f : Faithful J) (h : Rich J C) (k : IsCompact C) (K : Knot) (t : ℝ) :
    ∀ᶠ A : C in residual C, Approach J K t A →
      ∃ D H, Viewing J K t D H ∧ Native J K t H := by
  obtain ⟨V,o,eq⟩ := (approach_baire J K t C).residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at eq
  obtain ⟨W,w,rfl⟩ := isOpen_induced_iff.mp o
  filter_upwards [eq,reaches J K t C isClosed_univ] with A a v l
  obtain ⟨i,mi,n,e⟩ := l.hit
  obtain ⟨b,p,s⟩ := inner_box (inter_mem (isOpen_Ioo.mem_nhds mi)
    ((depth_ct J K t).continuousAt (gt_mem_nhds n)))
  have x := s.trans interior_subset
  have z := v i (mem_univ _) n.ne e (times b) (by rwa [nhdsWithin_univ])
  obtain ⟨B,r,u⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp z
  obtain ⟨U,y,j,m⟩ := mem_nhds_iff.mp (inter_mem r (w.mem_nhds (show A.val ∈ W from a.mp l)))
  let H := closure (U ∩ C)
  have c : ContinuousOn (proj J K t) (times b) := fun i mi =>
    (angle_ct (show depth J K t i < 0 from (x mi).2).ne).continuousWithinAt
  have co : IsCompact H := k.closure_of_subset inter_subset_right
  have hv : H ⊆ C := closure_minimal inter_subset_right k.isClosed
  have inc : U ∩ C ⊆ proj J K t '' times b := fun _ n => u ⟨(y n.1).1,n.2⟩
  obtain ⟨D,q,d⟩ := minimal_cover isCompact_Icc c co
    (closure_minimal inc (isCompact_Icc.image_of_continuousOn c).isClosed)
  refine ⟨D,H,⟨f,(q.trans x).trans inter_subset_left,fun i g => (x (q g)).2,
    ⟨A,subset_closure ⟨m,A.property⟩⟩,co,h.restrict j,d⟩,?_⟩
  have op : IsOpen ((Subtype.val : H → Pt) ⁻¹' U) := j.preimage continuous_subtype_val
  have den : Dense ((Subtype.val : H → Pt) ⁻¹' U) := by
    apply dense_iff_inter_open.mpr
    rintro V v ⟨B,i⟩
    obtain ⟨G,g,rfl⟩ := isOpen_induced_iff.mp v
    obtain ⟨z,q,r,s⟩ := mem_closure_iff.mp B.property G g i
    exact ⟨⟨z,subset_closure ⟨r,s⟩⟩,q,r⟩
  filter_upwards [residual_of_dense_open op den,(part_residual j hv).eventually eq]
    with x n u using u.mpr (y n).2

theorem Viewing.switch (v : Viewing J K t D C)
    (r : ∀ᶠ A : C in residual C, Recurs J K t A) :
    ∃ J' E H, World J' K t E H ∧ Native J' K t H := by
  let _ := isCompact_iff_compactSpace.mp v.compact
  let _ := v.nonempty.to_subtype
  have g := r.and ((native_piece v.faithful v.rich v.compact K t).and
    (native_piece (inv_faithful v.faithful) v.rich.invert v.compact K t))
  obtain ⟨A,q,a,b⟩ := (dense_of_mem_residual g).nonempty
  obtain ⟨J₀,D₀,C₀,w,z⟩ : ∃ J₀ D₀ C₀, Viewing J₀ K t D₀ C₀ ∧ Native J₀ K t C₀ :=
    q.dichotomy.elim (fun u => ⟨J,a u⟩) (fun u => ⟨invert J,b u⟩)
  obtain ⟨J',E,H,y,e⟩ := w.align
  exact ⟨J',E,H,y,e z⟩

end
end Tame.Angle

end
