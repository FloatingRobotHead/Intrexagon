module

public import PlanarPentagon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology

def Approximable (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space)
    (t : Fin 5 → ℝ) (i j : Fin 5) : Prop :=
  ∀ U ∈ 𝓝 t, ∃ v ∈ U, v i = t i ∧ v j = t j ∧
    (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M

variable {K : Knot} {p v : Fin 5 → ℝ} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d B : ℝ}
    {M : Space} {U : Set (Fin 5 → ℝ)}

theorem NarrowAt.replace_two (strict : NarrowAt (K.curve ∘ v) M B)
    (vin : v ∈ interior U) (vi : v i = p i) (vj : v j = p j)
    (plane : ∀ b, H (K.curve (v b)) = d) (off : H M ≠ d) :
    ∀ᶠ q in 𝓝 p, H (K.curve (q i)) = d → H (K.curve (q j)) = d →
      ∃ w ∈ U, w i = q i ∧ w j = q j ∧
        (∀ b, H (K.curve (w b)) = d) ∧ NarrowAt (K.curve ∘ w) M B := by
  let w := fun q : Fin 5 → ℝ => fun b => if b = i ∨ b = j then q b else v b
  have lim : Tendsto w (𝓝 p) (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun b => ?_
    by_cases h : b = i ∨ b = j
    · have eq : v b = p b := by rcases h with rfl | rfl <;> assumption
      simpa only [w, if_pos h, eq] using (continuous_apply b).tendsto p
    · simp only [w, if_neg h]
      exact tendsto_const_nhds
  have clim : Tendsto (fun q => K.curve ∘ w q) (𝓝 p) (𝓝 (K.curve ∘ v)) :=
    tendsto_pi_nhds.mpr fun b =>
      (K.continuous.tendsto (v b)).comp (tendsto_pi_nhds.mp lim b)
  filter_upwards [lim (mem_interior_iff_mem_nhds.mp vin),
    clim.eventually (strict.open_in_plane off)] with q hq good qi qj
  have on (b : Fin 5) : H (K.curve (w q b)) = d := by
    unfold w
    split
    · next h => rcases h with rfl | rfl <;> assumption
    · exact plane b
  exact ⟨w q,hq,by simp [w],by simp [w],on,good on⟩
theorem Approximable.nearby (ap : Approximable K H d M p i j)
    (off : H M ≠ d) (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, H (K.curve (q i)) = d → H (K.curve (q j)) = d →
      ∃ w ∈ U, w i = q i ∧ w j = q j ∧
        (∀ b, H (K.curve (w b)) = d) ∧ StrictAt (K.curve ∘ w) M := by
  obtain ⟨v,vin,vi,vj,plane,⟨⟨m⟩,full⟩⟩ := ap (interior U) (interior_mem_nhds.mpr hu)
  obtain ⟨R,lt⟩ := m.exists_bound
  have strict : NarrowAt (K.curve ∘ v) M R := ⟨⟨m,lt⟩,full⟩
  filter_upwards [strict.replace_two vin vi vj plane off] with q fit qi qj
  obtain ⟨w,h,wi,wj,on,good⟩ := fit qi qj
  exact ⟨w,h,wi,wj,on,good.strict⟩

theorem Approximable.late {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    {t : Fin 5 → ℝ} {i j : Fin 5} {s : ℕ → Fin 5 → ℝ}
    (ap : Approximable K H d M t i j) (conv : Tendsto s atTop (𝓝 t))
    (off : H M ≠ d) (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d) :
    ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop, ∃ v ∈ U, v i = s n i ∧ v j = s n j ∧
      (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M := by
  intro U hu
  filter_upwards [pi,pj,conv.eventually (ap.nearby off U hu)] with n hi hj fit using fit hi hj

end Tame.Triangle

end
