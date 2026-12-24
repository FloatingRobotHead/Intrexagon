module

public import Foundations
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

section

namespace WeakSakuma
open Set Topology Radial
open scoped OnePoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fills_off_infinity (dim : 3 ≤ Module.finrank ℝ E)
    {K : Set E} (hc : IsCompact K) (hne : K.Nonempty)
    {v : I → ↥((OnePoint.some '' K)ᶜ)} (hv : Fills v)
    (miss : ∀ t, (v t).val ≠ ∞) :
    ∃ w : I → ↥(Kᶜ), (∀ t, ((w t).val : OnePoint E) = (v t).val) ∧ Fills w := by
  obtain ⟨a,ha⟩ := hne
  let D := ({(a : OnePoint E)}ᶜ : Set (OnePoint E))
  let e : D ≃ₜ E := puncture a
  let U := (fun z => (e.symm z).val) ⁻¹' (OnePoint.some '' K)ᶜ
  have openU : IsOpen U := (hc.image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage
    e.symm.continuous.subtype_val
  let b : ↥((OnePoint.some '' K)ᶜ) → D :=
    fun x => ⟨x.val,fun h => x.property ⟨a,ha,(show x.val = (a : OnePoint E) from h).symm⟩⟩
  have cb : Continuous b := continuous_subtype_val.subtype_mk _
  have mem (x) : e (b x) ∈ U := by
    change (e.symm (e (b x))).val ∈ (OnePoint.some '' K)ᶜ
    rw [e.symm_apply_apply]
    exact x.property
  let j (x) : U := ⟨e (b x),mem x⟩
  have cj : Continuous j := (e.continuous.comp cb).subtype_mk _
  let q : D := ⟨∞,OnePoint.infty_ne_coe a⟩
  let p := e q
  have ne (t) : (j (v t)).val ≠ p :=
    fun eq => miss t (congrArg Subtype.val (e.injective eq))
  let w (t) := (⟨(j (v t)).val,(j (v t)).property,ne t⟩ : ↥(U \ {p}))
  have hw : Fills w := Fills.avoid_point dim openU (hv.map cj) p ne
  have finite (y : ↥(U \ {p})) : (e.symm y.val).val ≠ ∞ := by
    intro h
    have eq : e.symm y.val = q := Subtype.ext h
    exact y.property.2 ((e.apply_symm_apply _).symm.trans (congrArg e eq))
  choose g hg using fun y => OnePoint.ne_infty_iff_exists.mp (finite y)
  have cg : Continuous g := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    rw [show OnePoint.some ∘ g = (fun y => (e.symm y.val).val) from funext hg]
    exact (e.symm.continuous.comp continuous_subtype_val).subtype_val
  have memg (y) : g y ∈ Kᶜ := fun h => y.property.1 ⟨g y,h,hg y⟩
  refine ⟨_,?_,hw.map (cg.subtype_mk memg)⟩
  intro t
  exact (hg (w t)).trans (congrArg Subtype.val (e.symm_apply_apply (b (v t))))

variable {F : Domain → E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem compact_core (cf : Continuous F) : IsCompact (core F) := by
  have eq : core F = range (fun s : T => F (s,0)) := by
    ext x
    constructor
    · rintro ⟨⟨s,w⟩,hw,rfl⟩
      change w = 0 at hw
      exact ⟨s,by rw [hw]⟩
    rintro ⟨s,rfl⟩
    exact ⟨(s,0),rfl,rfl⟩
  rw [eq]
  exact isCompact_range (cf.comp (continuous_id.prodMk continuous_const))

theorem winding_one_disk (dim : 3 ≤ Module.finrank ℝ E) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) :
    TotalOne (OnePoint.some ∘ F) → ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧
      ∃ f : StandardDisk → E, ProperMap F m f := by
  rintro ⟨ns,h,one⟩
  refine disk_of_total cf hi ho ⟨ns,?_,one⟩
  intro n hn
  have w := h n hn
  unfold ExteriorWinding at w
  rw [show core (OnePoint.some ∘ F) = OnePoint.some '' core F from
    (image_image (@OnePoint.some E) F {p | p.2 = 0}).symm] at w
  obtain ⟨u,a,cu,eu,hu,ca,ha,na,v,hv,fill⟩ := w
  obtain ⟨v',hv',fill'⟩ := fills_off_infinity dim (compact_core cf)
    ⟨F (0,0),(0,0),rfl,rfl⟩ fill (fun t => by rw [hv]; exact OnePoint.coe_ne_infty _)
  exact ⟨u,a,cu,eu,hu,ca,ha,na,v',fun t => OnePoint.coe_injective ((hv' t).trans (hv t)),fill'⟩

end
end WeakSakuma

end

end
