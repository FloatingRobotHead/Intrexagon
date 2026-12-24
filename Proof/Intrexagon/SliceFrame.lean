module

public import Intrexagon.SliceSlopes
public import Intrexagon.WeakRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S : Set Pt} {z d u v : Pt} {m s y : ℝ}

variable {a b : ℚ} {J : Camera} {K : Knot} {p i j : ℝ}

def axes (a b : ℚ) (n : (b:ℝ) ≠ 0) (u : Pt) : Pt ≃ₜ Pt :=
  (Clear.frame a b n).trans (Homeomorph.subRight (shear a b u))

theorem axes_val (n : (b:ℝ) ≠ 0) (t : Pt) :
    axes a b n u t = shear a b t - shear a b u := rfl

@[simp] theorem axes_self (n : (b:ℝ) ≠ 0) :
    axes a b n u u = 0 := sub_self _

theorem axes_hull (n : (b:ℝ) ≠ 0) (S : Set Pt) :
    axes a b n u '' convexHull ℝ S = convexHull ℝ (axes a b n u '' S) := by
  let L : Pt →ₗ[ℝ] Pt := (form 1 (-(a:ℝ)/b)).prod (form 0 (b:ℝ)⁻¹)
  have h (p v : Pt) : axes a b n u (v +ᵥ p) = L v +ᵥ axes a b n u p := by
    change axes a b n u (v+p) = (form 1 (-(a:ℝ)/b) v,form 0 (b:ℝ)⁻¹ v) + axes a b n u p
    ext <;> simp only [axes_val,shear,form_apply,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add] <;> ring
  exact (AffineMap.mk (axes a b n u) L h).image_convexHull S

theorem axes_interior (n : (b:ℝ) ≠ 0) (S : Set Pt) :
    axes a b n u '' interior (convexHull ℝ S) =
      interior (convexHull ℝ (axes a b n u '' S)) := by
  rw [Homeomorph.image_interior,axes_hull]

theorem axes_form (n : (b:ℝ) ≠ 0) (s m : ℚ) (t : Pt) :
    form s m (axes a b n u t) =
    form s (((m-s*a)/b : ℚ):ℝ) t - form s (((m-s*a)/b : ℚ):ℝ) u := by
  simp only [axes_val,shear,form_apply,Prod.fst_sub,Prod.snd_sub,Rat.cast_inv,
    Rat.cast_sub,Rat.cast_mul,div_eq_mul_inv]
  ring

theorem swing (nc : ¬ Corner J K p i) (e : proj J K p i = u)
    (a b : ℚ) (n : (b:ℝ) ≠ 0) (s m : ℚ) (d : (s:ℝ) ≠ 0 ∨ (m:ℝ) ≠ 0) :
    ∃ᶠ j in 𝓝 i, form s m (axes a b n u (proj J K p j)) < 0 := by
  by_contra h
  apply nc
  refine ⟨s,(m-s*a)/b,?_,?_⟩
  · by_cases y : (s:ℝ) = 0
    · right
      simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,y,zero_mul,sub_zero]
      exact div_ne_zero (d.resolve_left (not_not.mpr y)) n
    exact .inl y
  filter_upwards [not_frequently.mp h] with j z
  rw [axes_form] at z
  rw [e]
  exact sub_nonneg.mp (not_lt.mp z)

theorem vertical (n : (b:ℝ) ≠ 0) {M : ℝ}
    (v : ConeBound (look J a b) K p M i j)
    (e : (axes a b n u (proj J K p i)).1 = (axes a b n u (proj J K p j)).1) :
    (axes a b n u (proj J K p i)).2 ≤ (axes a b n u (proj J K p j)).2 := by
  unfold ConeBound at v
  rw [proj_look,proj_look] at v
  simp only [axes_val,Prod.fst_sub,sub_left_inj] at e
  rw [e,sub_self,abs_zero,mul_zero] at v
  exact sub_le_sub_right (sub_nonpos.mp v) _

end
end Tame.Slice

end
