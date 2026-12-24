module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology
noncomputable section

variable {Z B X : Type*} [TopologicalSpace Z] [TopologicalSpace B]
  [TopologicalSpace X] [T2Space X] [T2Space B] [NormalSpace B]

theorem short_segment {S G : Set Z} (compact : IsCompact S) (good : IsOpen G)
    {hit : Z → X} (ch : Continuous hit) {p : ℝ → X} (cp : Continuous p)
    {t : ℝ} (atP : ∀ z ∈ S, hit z = p t → z ∈ G) :
    ∀ᶠ r in 𝓝 t, ∀ z ∈ S, hit z ∈ p '' Icc t r → z ∈ G := by
  let C := hit '' (S ∩ Gᶜ)
  have cC : IsCompact C := (compact.inter_right good.isClosed_compl).image ch
  have away : p t ∉ C := by
    rintro ⟨z,⟨hz,bad⟩,eq⟩
    exact bad (atP z hz eq)
  have mem := (cC.isClosed.isOpen_compl.preimage cp).mem_nhds (x := t) away
  obtain ⟨a,b,ht,near,sub⟩ := exists_Icc_mem_subset_of_mem_nhds mem
  filter_upwards [near] with r hr
  rintro z hz ⟨u,hu,eq⟩
  exact by_contra fun bad =>
    sub (Icc_subset_Icc ht.1 hr.2 hu) ⟨z,⟨hz,bad⟩,eq.symm⟩

theorem raise_threshold {C U : Set B} (compact : IsCompact C)
    (oU : IsOpen U) (sub : C ⊆ U) {T₀ : B → ℝ} (cT : Continuous T₀) (high : ℝ) :
    ∃ T : B → ℝ, Continuous T ∧ (∀ b, T₀ b ≤ T b) ∧
      (∀ b, b ∉ U → high ≤ T b) ∧ EqOn T T₀ C := by
  obtain ⟨f,zero,one,bound⟩ := exists_continuous_zero_one_of_isClosed compact.isClosed
    oU.isClosed_compl (disjoint_left.mpr fun _ h h' => h' (sub h))
  refine ⟨fun b => T₀ b + f b * max 0 (high - T₀ b),
    cT.add (f.continuous.mul (continuous_const.max (continuous_const.sub cT))),?_,?_,?_⟩
  · exact fun b => le_add_of_nonneg_right (mul_nonneg (bound b).1 (le_max_left _ _))
  · intro b hb
    have e : f b = 1 := one hb
    simp only [e,one_mul]
    exact sub_le_iff_le_add'.mp (le_max_right ..)
  intro b hb
  have e : f b = 0 := zero hb
  simp only [e,zero_mul,add_zero]

theorem threshold {S : Set Z} (compact : IsCompact S)
    {hit : Z → X} (ch : Continuous hit) {p : ℝ → X} (cp : Continuous p)
    {base : Z → B} (cb : Continuous base) {station : Z → ℝ} (cs : Continuous station)
    {T₀ : B → ℝ} (cT : Continuous T₀) {U : Set B} (oU : IsOpen U)
    {t δ : ℝ} {marker : ℝ → Prop} (freq : ∃ᶠ r in 𝓝 t, marker r)
    (atP : ∀ z ∈ S, hit z = p t → base z ∈ U ∧ |station z - T₀ (base z)| < δ)
    (high : ℝ) :
    ∃ (r : ℝ) (T : B → ℝ), marker r ∧ Continuous T ∧
      (∀ b, T₀ b ≤ T b) ∧ (∀ b, b ∉ U → high ≤ T b) ∧
      ∀ z ∈ S, hit z ∈ p '' Icc t r →
        |station z - T (base z)| < δ := by
  let G := base ⁻¹' U ∩ {z | |station z - T₀ (base z)| < δ}
  have good : IsOpen G := (oU.preimage cb).inter
    (isOpen_lt (cs.sub (cT.comp cb)).abs continuous_const)
  obtain ⟨r,mr,ok⟩ := (freq.and_eventually (short_segment compact good ch cp atP)).exists
  let C := base '' (S ∩ hit ⁻¹' (p '' Icc t r))
  have cC : IsCompact C := (compact.inter_right
    ((isCompact_Icc.image cp).isClosed.preimage ch)).image cb
  have sub : C ⊆ U := by
    rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    exact (ok z hz h).1
  obtain ⟨T,cont,above,out,eq⟩ := raise_threshold cC oU sub cT high
  refine ⟨r,T,mr,cont,above,out,fun z hz h => ?_⟩
  rw [eq (show base z ∈ C from ⟨z,⟨hz,h⟩,rfl⟩)]
  exact (ok z hz h).2

end
end Tame.Ray.Box.Mixed.Sweep

end
