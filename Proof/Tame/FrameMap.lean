module

public import Tame.Reduction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model
noncomputable section

variable (A U W Z : Space) (p : ℝ)

theorem frameMap_range :
    LinearMap.range (frameMap A U W Z p).linear =
      Submodule.span ℝ {U-A, W-A, Z-A} := by
  let M := Submodule.span ℝ {U-A, W-A, Z-A}
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have mem (y : Space) : frameMap A U W Z p y - A ∈ M :=
      frameMap_mem A U W Z p M y A (by simp)
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    have h := (frameMap A U W Z p).linear_apply_vsub x 0
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at h
    rw [h]
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem (mem x) (mem 0)
  · let Q := modelSpaceVertex p (0,0,0) (0,0,0)
    have mem (r : Fin 6) : framePoints A U W Z p (0,0,0) (0,0,0) r - A ∈
        LinearMap.range (frameMap A U W Z p).linear := by
      refine ⟨Q r - Q 4, ?_⟩
      have h := (frameMap A U W Z p).linearMap_vsub (Q r) (Q 4)
      rw [vsub_eq_sub, vsub_eq_sub] at h
      simp only [Q, frameMap_projection] at h
      exact h
    apply Submodule.span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨mem 1, Set.insert_subset_iff.mpr
      ⟨mem 3, Set.singleton_subset_iff.mpr (mem 2)⟩⟩

theorem frameMap_bijective_iff :
    Function.Bijective (frameMap A U W Z p) ↔
      Submodule.span ℝ {U-A, W-A, Z-A} = ⊤ := by
  rw [← frameMap_range, LinearMap.range_eq_top, ← AffineMap.linear_bijective_iff]
  exact ⟨fun h => h.2, fun h => ⟨LinearMap.injective_iff_surjective.mpr h, h⟩⟩

theorem frameMap_plane {H : Space →ₗ[ℝ] ℝ} {a : ℝ}
    (hA : H A = a) (hU : H U = a) (hW : H W = a) (hZ : H Z = a) (q : Point) :
    H (frameMap A U W Z p (toSpace q)) = a := by
  have mem := frameMap_mem A U W Z p H.ker (toSpace q) A
    (by simp) (by simp [hU,hA]) (by simp [hW,hA]) (by simp [hZ,hA])
  simpa only [LinearMap.mem_ker, map_sub, hA, sub_eq_zero] using mem

theorem frame_order {p : ℝ} {v w : Point} (P : Fin 6 → Space)
    (red : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace v) = P 2)
    (blue : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace w) = P 5) (i : Fin 6) :
    framePoints (P 0) (P 1) (P 3) (P 4) p v w (cyclicIndex i) = P i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl, rfl, red, rfl, rfl, blue⟩

theorem frame_image {p : ℝ} {v w : Point} (P : Fin 6 → Space)
    (red : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace v) = P 2)
    (blue : frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace w) = P 5) (i : Fin 6) :
    frameMap (P 0) (P 1) (P 3) (P 4) p (modelSpaceVertex p v w (cyclicIndex i)) = P i :=
  (frameMap_projection _ _ _ _ _ _ _ _).trans (frame_order P red blue i)

section Inscribed
variable (K : Knot) (t : Fin 6 → ℝ)

local notation "A₀" => K.curve (t 0)
local notation "U₀" => K.curve (t 1)
local notation "W₀" => K.curve (t 3)
local notation "Z₀" => K.curve (t 4)

def knotFrame (p : ℝ) : Space →ᵃ[ℝ] Space := frameMap A₀ U₀ W₀ Z₀ p

variable {p : ℝ} {v w : Point}

theorem frame_at_time
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) (i : Fin 6) :
    framePoints A₀ U₀ W₀ Z₀ p v w (cyclicIndex i) = K.curve (t i) :=
  frame_order (K.curve ∘ t) red blue i

theorem of_spanning_frame (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (span : Submodule.span ℝ {U₀-A₀, W₀-A₀, Z₀-A₀} = ⊤)
    (model : ModelCertificate p v w)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    Minor.HasCertificate K := by
  have bij := (frameMap_bijective_iff A₀ U₀ W₀ Z₀ p).mpr span
  apply of_invertible_image K model t ord width (AffineEquiv.ofBijective bij)
  exact frame_image (K.curve ∘ t) red blue

def recordOfFrame (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5))
    {H : Space →ₗ[ℝ] ℝ} {a : ℝ} {n : Space} (unit : H n = 1)
    (hA : H A₀ = a) (hU : H U₀ = a) (hW : H W₀ = a) (hZ : H Z₀ = a) :
    Record K p v w where
  t := t
  ord := ord
  width := width
  P := framePoints A₀ U₀ W₀ Z₀ p v w
  at_time := frame_at_time K t red blue
  f := knotFrame K t p
  projection := frameMap_projection A₀ U₀ W₀ Z₀ p v w
  H := H
  a := a
  n := n
  unit := unit
  plane r := by
    rw [← frameMap_projection]
    exact frameMap_plane A₀ U₀ W₀ Z₀ p hA hU hW hZ _

theorem hexagon_or_frame_record (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (model : ModelCertificate p v w)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    Minor.HasCertificate K ∨
      ∃ R : Record K p v w, R.t = t ∧ R.f = knotFrame K t p ∧
        R.P = framePoints A₀ U₀ W₀ Z₀ p v w := by
  let M := Submodule.span ℝ {U₀-A₀, W₀-A₀, Z₀-A₀}
  by_cases span : M = ⊤
  · exact Or.inl (of_spanning_frame K t ord width span model red blue)
  right
  obtain ⟨n,hn⟩ : ∃ n : Space, n ∉ M := by
    by_contra! h
    exact span (top_unique (fun x _ => h x))
  have hn' : M.mkQ n ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero M).mp h)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hn'
  let H := φ.comp M.mkQ
  have eq (x : Space) (hx : x-A₀ ∈ M) : H x = H A₀ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    have h : M.mkQ (x-A₀) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hx
    change φ (M.mkQ (x-A₀)) = 0
    rw [h, map_zero]
  exact ⟨recordOfFrame K t ord width red blue (H := H) (n := n) hφ rfl
    (eq U₀ (Submodule.subset_span (by simp))) (eq W₀ (Submodule.subset_span (by simp)))
    (eq Z₀ (Submodule.subset_span (by simp))), rfl, rfl, rfl⟩

end Inscribed
end
end Tame.Lift

end
