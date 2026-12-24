module

public import EqualTaperHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {P I : Set Space} {ε : ℝ}

theorem taper (hi : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (pos : 0 < ε) {S : Set Space} (op : IsOpen S) (sub : I ⊆ S) :
    ∃ V : Set Space, IsOpen V ∧ I ⊆ V ∧ closure V ⊆ S ∧
      ∃ r : Space → ℝ, Continuous r ∧ (∀ y, |r y| < ε) ∧ (∀ y ∈ I, r y = 0) ∧
        (∀ y ∈ V, y ∈ range K.curve → y ∉ I → E.H y - E.d + r y ≠ 0) ∧
        (∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
          (∀ᶠ v in 𝓝 t, 0 ≤ E.H (K.curve v) - E.d + r (K.curve v)) ∧
          (∀ᶠ v in 𝓝 s, E.H (K.curve v) - E.d + r (K.curve v) ≤ 0)) ∧
        (∀ y ∈ range K.curve, y ∉ V → r y = 0) ∧
        (∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P) := by
  have zero (y) (hy : y ∈ I) : E.H y - E.d = 0 := by
    have h := hi.on_plane hy
    rw [E.plane] at h
    exact sub_eq_zero.mpr h
  have cp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  by_cases full : ∀ x, K.curve x ∈ I
  · obtain ⟨V,ov,iv,cv⟩ := normal_exists_closure_subset (hi.isClosed cp) op sub
    have all : range K.curve ⊆ I := range_subset_iff.mpr full
    have h0 (t) := zero _ (full t)
    exact ⟨V,ov,iv,cv,fun _ => 0,continuous_const,fun _ => by simpa using pos,
      fun _ _ => rfl,fun _ _ h off => (off (all h)).elim,
      fun _ _ => ⟨Eventually.of_forall fun v => by simp [h0 v],
        Eventually.of_forall fun v => by simp [h0 v]⟩,
      fun _ _ _ => rfl,fun _ _ h out => (out (iv (all h))).elim⟩
  push Not at full
  obtain ⟨x,hx⟩ := full
  obtain ⟨l,a,b,r,la,ab,br,rl,eq,small,L,R,hl,hr⟩ :=
    taper_cuts hi E ini term (half_pos (half_pos pos)) op sub hx
  obtain ⟨f,cf,bf,fi,nz,signs,ext⟩ :=
    taper_height (E.H.continuous_of_finiteDimensional.sub continuous_const) zero
      la ab br rl eq L R pos hl hr

  let A := K.curve '' Icc l r
  let B := K.curve '' Icc r (l+1)
  have cover : range K.curve = A ∪ B := arc_pair_cover K (la.trans (ab.trans br)) rl
  have clear : A ⊆ (B ∩ P)ᶜ := by
    rintro y hy ⟨hb,hp⟩
    rw [E.plane] at hp
    rcases arc_pair_ends K hy hb with rfl | rfl
    · exact L.ne' (sub_eq_zero.mpr hp)
    exact R.ne (sub_eq_zero.mpr hp)
  obtain ⟨V,ov,av,cv⟩ := normal_exists_closure_subset
    (isCompact_Icc.image K.continuous).isClosed
    (op.inter (((isCompact_Icc.image K.continuous).isClosed.inter cp).isOpen_compl))
    (subset_inter small clear)
  have rest {y} (h : y ∈ range K.curve) (out : y ∉ V) : y ∈ B :=
    (cover.subset h).resolve_left (mt (@av y) out)
  refine ⟨V,ov,?_,cv.trans inter_subset_left,f,cf,bf,fi,?_,@signs,
    fun _ h out => ext _ (rest h out),fun _ hy h out on => (cv hy).2 ⟨rest h out,on⟩⟩
  · rw [eq]
    exact (image_mono (Icc_subset_Icc la.le br.le)).trans av
  intro y hy h out
  rcases cover.subset h with ⟨s,hs,rfl⟩|hb
  · exact nz _ hs out
  rw [ext _ hb,add_zero]
  exact fun he => (cv (subset_closure hy)).2 ⟨hb,E.plane.symm ▸ sub_eq_zero.mp he⟩

end
end Tame.Ray.Box.Common

end
