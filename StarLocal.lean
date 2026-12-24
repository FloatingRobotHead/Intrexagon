module
public import PunctureBase
public import LinkCount

@[expose] public section
namespace WeakSakuma
open Set Function Topology Terminal Filter Metric
noncomputable section

namespace Presentation.Rise.Triangulation
open Radial
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

theorem link_exact_of_trivial (local_chart : ∀ p : H.B.X, ∀ U ∈ 𝓝 p,
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ LocalTrivial ↥(W \ {p})) (v : D.V) :
    CoversExact (linkFamily D.star v) := by
  classical
  let p := D.tip v
  have off (k : D.V) (ne : k ≠ v) : p.val k = 0 := ite_eq_right ne
  have pv : p.val v = 1 := ite_eq_left rfl
  have other (x : ↥D.K.points) (ne : x ≠ p) : ∃ i ≠ v, 0 < x.val i := by
    by_contra impossible
    apply ne
    exact Tower.Complex.from_all_but_one x p v fun i h =>
      (le_antisymm (le_of_not_gt fun g => impossible ⟨i,h,g⟩) (D.K.nonneg _ x.property i)).trans
        (off i h).symm
  obtain ⟨W,near,into,loc⟩ := local_chart (D.e p) (D.star v)
    ((D.K.star_open D.e v).mem_nhds (by
      change 0 < (D.e.symm (D.e p)).val v
      rw [D.e.symm_apply_apply,pv]
      exact one_pos))
  let : CompactSpace ↥D.K.points := isCompact_iff_compactSpace.mp D.K.compact

  let C := (D.e ⁻¹' interior W)ᶜ
  have c : IsCompact C := (isOpen_interior.preimage D.e.continuous).isClosed_compl.isCompact
  have small : ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ C, x.val v < t := by
    apply c.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨k,hk,pos⟩ := other x (by rintro rfl; exact hx (mem_interior_iff_mem_nhds.mpr near))
    have lt : x.val v < 1 := (Finset.single_lt_sum hk (Finset.mem_univ _) (Finset.mem_univ _) pos
      (fun i _ _ => D.K.nonneg _ x.property i)).trans_eq (D.K.total _ x.property)
    exact ((continuous_apply v).comp continuous_snd.subtype_val).continuousAt.eventually_lt
      continuous_fst.continuousAt lt
  obtain ⟨t,hi,ht⟩ := small.exists_lt
  let Y := W \ {D.e p}
  let g := fun y : ↥Y => D.e.symm y.val
  let U (i : LinkVertex D.star v) := {x : ↥D.K.points | t < x.val v ∧ 0 < x.val i.val}
  have has (i) : U i ⊆ range g := by
    intro x hx
    have ne : D.e x ≠ D.e p := fun h => hx.2.ne' (by rw [D.e.injective h,off _ i.property.1])
    exact ⟨⟨D.e x,interior_subset (not_not.mp fun h => hx.1.not_gt (ht x h)),ne⟩,D.e.symm_apply_apply x⟩
  let : TopologicalSpace Bit := ⊥
  let : DiscreteTopology Bit := ⟨rfl⟩
  apply BitCover.exact_on (fun Z => loc Z.proj FiberBundle.isCoveringMap
    (fun y => ⟨⟨y,(0 : Bit)⟩,rfl⟩)) (Subtype.val : ↥Y → H.B.X) _ (fun i => g ⁻¹' U i)
  · exact fun i => ((D.K.star_open D.e v).inter (D.K.star_open D.e i.val)).preimage
      continuous_subtype_val
  · intro y
    obtain ⟨k,hk,h⟩ := other (g y) fun e =>
      y.property.2 ((D.e.apply_symm_apply y.val).symm.trans (congrArg D.e e))
    exact ⟨⟨k,hk,y.val,into y.property.1,h⟩,into y.property.1,h⟩
  · exact fun i y h => ⟨into y.property.1,h.2⟩
  · intro i
    have eg : IsInducing g := D.e.symm.isInducing.comp IsInducing.subtypeVal
    apply eg.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (has i)]
    exact StarGraph.region_preconnected i.val (fun _ h => h.2) fun _ a _ b _ m =>
      ⟨(lt_min a.1 b.1).trans_le (m v),(lt_min a.2 b.2).trans_le (m i.val)⟩
  rintro i j ⟨x,⟨xv,xi⟩,_,xj⟩
  have nb : {z : D.V → ℝ | t < z v} ∈ 𝓝 p.val :=
    (continuous_apply v).continuousAt (lt_mem_nhds (hi.trans_eq pv.symm))
  obtain ⟨z,hz,m,keep⟩ := D.K.near_face p.property (D.e.symm x).property
    (fun k e => off _ (fun a => xv.ne' (a ▸ e))) nb
  have pos (k) (h : 0 < (D.e.symm x).val k) : 0 < z k :=
    (D.K.nonneg _ m k).lt_of_ne (fun e => h.ne' ((keep k).mp e.symm))
  obtain ⟨y,hy⟩ := has i (show (⟨z,m⟩ : ↥D.K.points) ∈ U i from ⟨hz,pos _ xi⟩)
  exact ⟨y,show g y ∈ U i by rw [hy]; exact ⟨hz,pos _ xi⟩,
    show g y ∈ U j by rw [hy]; exact ⟨hz,pos _ xj⟩⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
