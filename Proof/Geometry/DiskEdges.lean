module
public import PlanarOpen

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function Filter
open scoped Classical
noncomputable section
namespace DiskEdge

abbrev P := ℝ × ℝ

variable {V : Type} [Fintype V] {K : Tower.Complex V}
  (coord : StandardDisk ≃ₜ ↥K.points)

theorem no_half {x : ↥K.points} (hx : ‖(coord.symm x).val‖ < 1)
    {s : Set ↥K.points} (hs : s ∈ 𝓝 x) {f : ↥K.points → P}
    (c : Continuous f) (inj : InjOn f s) (zero : (f x).2 = 0)
    (nn : ∀ y ∈ s, 0 ≤ (f y).2) : False := by
  have near : coord ⁻¹' s ∈ 𝓝 (coord.symm x) :=
    coord.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  have h := plane_image near hx (c.comp coord.continuous)
    (fun _ ha _ hb e => coord.injective (inj ha hb e))
  rw [image_comp,image_preimage_eq _ coord.surjective,comp_apply,coord.apply_symm_apply] at h
  have q : Ici (0:ℝ) ∈ 𝓝 (f x).2 := mem_of_superset (isOpenMap_snd.image_mem_nhds h) (by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact nn y hy)
  rw [← mem_interior_iff_mem_nhds,interior_Ici] at q
  exact zero.symm.not_lt q

def wings (K : Tower.Complex V) (i j : V) : Set V :=
  {k | k ≠ i ∧ k ≠ j ∧ ∃ y : ↥K.points, y.val i ≠ 0 ∧ y.val j ≠ 0 ∧ y.val k ≠ 0}

theorem coord_nhds (x : ↥K.points) (i : V) (h : x.val i ≠ 0) :
    ∀ᶠ y in 𝓝 x, y.val i ≠ 0 := by
  have c := (continuous_apply i).comp (continuous_subtype_val (p := fun t : V → ℝ => t ∈ K.points))
  exact c.continuousAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h)

theorem two_wings (x : ↥K.points) (hx : ‖(coord.symm x).val‖ < 1)
    (i j : V) (ij : i ≠ j) (h : ∀ k, x.val k ≠ 0 ↔ k = i ∨ k = j) :
    ∃ a ∈ wings K i j, ∃ b ∈ wings K i j, a ≠ b := by
  let s := {y : ↥K.points | y.val i ≠ 0 ∧ y.val j ≠ 0}
  have hs : s ∈ 𝓝 x := (coord_nhds x i ((h i).mpr (.inl rfl))).and
    (coord_nhds x j ((h j).mpr (.inr rfl)))
  by_contra no
  have one : ∃ a : V, ∀ b ∈ wings K i j, b = a := by
    by_cases m : (wings K i j).Nonempty
    · obtain ⟨a,ha⟩ := m
      exact ⟨a,fun b hb => by_contra fun ne => no ⟨b,hb,a,ha,ne⟩⟩
    exact ⟨i,fun b hb => (m ⟨b,hb⟩).elim⟩
  obtain ⟨a,ha⟩ := one
  let f := fun y : ↥K.points => (y.val i,1 - (y.val i + y.val j))
  have ci : Continuous fun y : ↥K.points => y.val i := (continuous_apply i).comp continuous_subtype_val
  have cj : Continuous fun y : ↥K.points => y.val j := (continuous_apply j).comp continuous_subtype_val
  have cf : Continuous f := ci.prodMk (continuous_const.sub (ci.add cj))
  have eq : x.val i + x.val j = 1 := by
    rw [← Fintype.sum_eq_add i j ij (fun k hk => by_contra fun hn =>
      ((h k).mp hn).elim hk.1 hk.2)]
    exact K.total _ x.property
  apply no_half coord hx hs cf _ (sub_eq_zero.mpr eq.symm)
  · intro y _
    apply sub_nonneg.mpr
    rw [← K.total _ y.property,← Finset.sum_pair ij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => K.nonneg _ y.property k)
  intro y hy z hz same
  have ei : y.val i = z.val i := congrArg Prod.fst same
  have ej : y.val j = z.val j := by
    have e : 1 - (y.val i + y.val j) = 1 - (z.val i + z.val j) := congrArg Prod.snd same
    linarith
  apply from_all_but_one y z a
  intro k ka
  by_cases ki : k = i
  · exact ki.symm ▸ ei
  by_cases kj : k = j
  · exact kj.symm ▸ ej
  have zero (u : ↥K.points) (hu : u ∈ s) : u.val k = 0 :=
    by_contra fun ne => ka (ha k ⟨ki,kj,u,hu.1,hu.2,ne⟩)
  exact (zero y hy).trans (zero z hz).symm

end DiskEdge
end
end WeakSakuma.Tower.Complex
end
