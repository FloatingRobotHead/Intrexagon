module
public import BandInterior

@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section
variable {b : T × I → StandardDisk}

theorem band_interior (eb : IsEmbedding b) :
    IsOpen (b '' {p : T × I | 0 < p.2 ∧ p.2 < 1}) ∧
      ∀ s, diskBoundary s ∉ b '' {p : T × I | 0 < p.2 ∧ p.2 < 1} := by
  let U := {p : T × I | 0 < p.2 ∧ p.2 < 1}
  let j := diskPlane
  have ej := diskPlane_emb
  apply inside_of_open
  show IsOpen (j '' (b '' U))
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨_,⟨⟨s,t⟩,⟨lo,hi⟩,rfl⟩,rfl⟩
  have cov : IsCoveringMap modOne := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨A,oA,mA,ia⟩ := cov.isLocalHomeomorph.isLocallyInjective 0
  let c := Set.projIcc (0:ℝ) 1 zero_le_one
  have cc : Continuous c := continuous_projIcc
  let f : ℝ × ℝ → T × I := fun x => (s + modOne x.1,c x.2)
  have cf : Continuous f :=
    (continuous_const.add (modOne_cont.comp continuous_fst)).prodMk (cc.comp continuous_snd)
  let R := A ×ˢ Ioo (0:ℝ) 1
  have nh : R ∈ 𝓝 ((0:ℝ),t.val) :=
    (oA.prod isOpen_Ioo).mem_nhds ⟨mA,lo,hi⟩
  have restrict (x : ℝ × ℝ) (hx : x ∈ R) : (f x).2.val = x.2 := by
    change (Set.projIcc (0:ℝ) 1 zero_le_one x.2).val = x.2
    rw [Set.projIcc_of_mem _ (show x.2 ∈ Icc (0:ℝ) 1 from ⟨hx.2.1.le,hx.2.2.le⟩)]
  have same : f (0,t.val) = (s,t) := by
    apply Prod.ext
    · simp [f]
    exact Subtype.ext (restrict _ (mem_of_mem_nhds nh))
  have inj : InjOn (j ∘ b ∘ f) R := by
    intro x hx y hy eq
    have k : f x = f y := eb.injective (ej.injective eq)
    have m : s + modOne x.1 = s + modOne y.1 := congrArg Prod.fst k
    exact Prod.ext (ia hx.1 hy.1 (add_left_cancel m))
      ((restrict _ hx).symm.trans ((congrArg (fun p : T × I => p.2.val) k).trans (restrict _ hy)))
  have around := plane_interior nh
    (ej.continuous.comp (eb.continuous.comp cf)).continuousOn inj
  simp only [comp_apply,same] at around
  apply mem_of_superset around
  rintro _ ⟨x,hx,rfl⟩
  have into : f x ∈ U := by
    change 0 < (f x).2.val ∧ (f x).2.val < 1
    rw [restrict x hx]
    exact hx.2
  exact mem_image_of_mem j (mem_image_of_mem b into)

theorem band_open (eb : IsEmbedding b) :
    IsOpen (b '' {p : T × I | 0 < p.2 ∧ p.2 < 1}) := (band_interior eb).1

theorem band_inside (eb : IsEmbedding b) (s : T) {t : I} (lo : 0 < t) (hi : t < 1)
    (r : T) : b (s,t) ≠ diskBoundary r := by
  exact fun bad => (band_interior eb).2 r ⟨(s,t),⟨lo,hi⟩,bad⟩

end
end WeakSakuma
end
