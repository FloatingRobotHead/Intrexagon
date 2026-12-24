module
public import PlaneChart
public import TerminalCells

@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter Module
noncomputable section

private theorem disk_inside_dense :
    Dense {z : StandardDisk | ‖z.val‖ < 1} := by
  intro z
  have im : Subtype.val '' {z : StandardDisk | ‖z.val‖ < 1} = Metric.ball (0 : ℂ) 1 := by
    have h := image_preimage_eq_of_subset (f := (Subtype.val : StandardDisk → ℂ))
      (show Metric.ball (0:ℂ) 1 ⊆ range _ by rw [Subtype.range_val]; exact Metric.ball_subset_closedBall)
    simpa only [Metric.ball,dist_zero_right,preimage_ofPred_eq] using h
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,im,closure_ball _ one_ne_zero]
  exact z.property

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : StandardDisk → E} {P L : Set (AffineSubspace ℝ E)}

private theorem planes_equal {p q : AffineSubspace ℝ E} (ed : IsEmbedding d)
    {z : StandardDisk} (hz : ‖z.val‖ < 1)
    (dp : finrank ℝ p.direction ≤ 2) (dq : finrank ℝ q.direction ≤ 2)
    (lp : ∀ᶠ w in 𝓝 z, d w ∈ p) (lq : ∀ᶠ w in 𝓝 z, d w ∈ q) : p = q := by
  have ip := AffineSubspace.direction_le (show p ⊓ q ≤ p from inf_le_left)
  have iq := AffineSubspace.direction_le (show p ⊓ q ≤ q from inf_le_right)
  have rank := (disk_in_plane (p := p ⊓ q) ed hz
    ((Submodule.finrank_mono ip).trans dp) (lp.and lq)).1
  have eq : p.direction = q.direction :=
    (Submodule.eq_of_le_of_finrank_le ip (dp.trans rank)).symm.trans
      (Submodule.eq_of_le_of_finrank_le iq (dq.trans rank))
  exact AffineSubspace.ext_of_direction_eq eq ⟨d z,lp.self_of_nhds,lq.self_of_nhds⟩

private theorem plane_regular_dense (ed : IsEmbedding d)
    (fp : P.Finite) (fl : L.Finite)
    (dp : ∀ p ∈ P, finrank ℝ p.direction ≤ 2)
    (dl : ∀ l ∈ L, finrank ℝ l.direction ≤ 1)
    (cp : ∀ x ∈ range d, ∃ p ∈ P, x ∈ p) :
    range d ⊆ closure {x ∈ range d | ∃ p, PlaneRegular P L x p} := by
  let : Finite ↥(P ∪ L) := (fp.union fl).to_subtype
  let A (r : AffineSubspace ℝ E) := d ⁻¹' (r : Set E)
  let U := {z : StandardDisk | ‖z.val‖ < 1}
  let D := {z : StandardDisk | ∀ r : ↥(P ∪ L), z ∈ A r.val → A r.val ∈ 𝓝 z}
  have de : Dense D := dense_stable (T := fun r : ↥(P ∪ L) => A r.val)
    (fun r => r.val.isClosed_of_finiteDimensional.preimage ed.continuous)
  have dense := disk_inside_dense.inter_of_isOpen_left de
    (isOpen_lt continuous_subtype_val.norm continuous_const)
  refine Subset.trans ?_ (Subset.trans (image_closure_subset_closure_image
    (s := U ∩ D) ed.continuous) (closure_mono ?_))
  · rintro _ ⟨z,rfl⟩
    exact ⟨z,dense z,rfl⟩
  rintro _ ⟨z,⟨hz,hgood⟩,rfl⟩
  have localP (p : AffineSubspace ℝ E) (hp : p ∈ P ∪ L) (m : d z ∈ p) :
      ∀ᶠ w in 𝓝 z, d w ∈ p := hgood ⟨p,hp⟩ m
  obtain ⟨p,hp,m⟩ := cp (d z) (mem_range_self z)
  refine ⟨mem_range_self z,p,hp,m,?_,?_⟩
  · exact fun q hq k => planes_equal ed hz (dp q hq) (dp p hp)
      (localP q (.inl hq) k) (localP p (.inl hp) m)
  intro l hl k
  have d1 := dl l hl
  have d2 := (disk_in_plane ed hz (d1.trans (by norm_num)) (localP l (.inr hl) k)).1
  omega

theorem disk_regular (ed : IsEmbedding d)
    (fp : P.Finite) (fl : L.Finite)
    (dp : ∀ p ∈ P, finrank ℝ p.direction ≤ 2)
    (dl : ∀ l ∈ L, finrank ℝ l.direction ≤ 1)
    (cp : ∀ x ∈ range d, ∃ p ∈ P, x ∈ p)
    (cl : ∀ x ∈ range (d ∘ diskBoundary), ∃ l ∈ L, x ∈ l) :
    range d ⊆ closure {x ∈ range d | ∃ p, PlaneRegular P L x p} ∧
      ∀ x ∈ range d, ∀ p, PlaneRegular P L x p → range d ∈ 𝓝[(p : Set E)] x := by
  refine ⟨plane_regular_dense ed fp fl dp dl cp,?_⟩
  rintro _ ⟨z,rfl⟩ p ⟨hp,_,onlyP,off⟩
  rcases disk_cases z with ⟨s,rfl⟩ | hz
  · obtain ⟨l,hl,m⟩ := cl _ (mem_range_self s)
    exact (off l hl m).elim
  have unique : ∀ᶠ w in 𝓝 z, ∀ q ∈ P, d w ∈ q → q = p := by
    apply (eventually_all_finite fp).mpr
    intro q hq
    by_cases h : q = p
    · exact Eventually.of_forall (fun _ _ => h)
    have n : d z ∈ (q : Set E)ᶜ := fun m => h (onlyP q hq m)
    have near : ∀ᶠ w in 𝓝 z, d w ∉ q :=
      ed.continuous.continuousAt (q.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds n)
    exact near.mono fun _ nw hw => (nw hw).elim
  refine (disk_in_plane ed hz (dp p hp) ?_).2
  filter_upwards [unique] with w hw
  obtain ⟨q,hq,m⟩ := cp _ (mem_range_self w)
  exact (hw q hq m) ▸ m

end
end WeakSakuma
end
